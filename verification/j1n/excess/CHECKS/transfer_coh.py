from argparse import ArgumentParser
from itertools import product
from math import gcd, prod
from pathlib import Path
from runpy import run_path


LIB = run_path(str(Path(__file__).with_name('coboundary.py')))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def multiply(row, other, primes):
    return tuple(left * right % prime for left, right, prime in zip(row, other, primes, strict=True))


def direct_group(generators, primes):
    identity = tuple(1 for _ in primes)
    group = {identity}
    border = [identity]
    while border:
        start = border.pop()
        for generator in generators:
            target = multiply(start, generator, primes)
            if target not in group:
                group.add(target)
                border.append(target)
    return group


def cube_label(group, primes):
    return all(len({row[slot] for row in group}) % 3 == 0 for slot in range(len(primes))) and not any(
        all((value * value + value + 1) % prime == 0 for value, prime in zip(row, primes, strict=True))
        for row in group)


def run(mutation):
    primes = (13, 19, 43)
    group = direct_group(((3, 17, 1), (1, 1, 6), (12, 18, 42)), primes)
    projected = {row[:2] for row in group}
    check(len(group) == 54 and len(projected) == 18 and cube_label(group, primes) and
          cube_label(projected, primes[:2]), 'rational primary labels differ from C3')
    kernel = len(group) // len(projected)
    degree, remainder = divmod(43**2 - 1, 1 if mutation == 'degree' else kernel)
    check(not remainder and gcd(degree, 3) == 1, 'degree does not detect three-primary pullback')
    level = prod(primes[:2])
    generator = next(value for value in range(level) if (value % 13, value % 19) == (3, 17))
    surface = LIB['SF']['Surface'](level, (generator,))
    check({(unit % 13, unit % 19) for unit in surface.group} == projected, 'wrong period curve')
    denominator, rows, prime = LIB['SF']['sections'](surface)
    permutations = surface.permutations()
    if mutation == 'galois':
        permutations = [list(range(len(surface.cusps))) for _ in permutations]
    check(any(any(index != target for index, target in enumerate(perm)) for perm in permutations),
          'missing cyclotomic action')
    index, rank, divisors = LIB['result'](denominator, rows, permutations, 12 * 18)
    check(not any(entries for _, entries in divisors), 'nonzero integral coboundary torsion')
    print(f'C: H at 10621 has order {len(group)}. At 247, H=<−1,{generator}> has order {len(projected)}; '
          f'axis kernel={kernel}, degree={degree}, both rational cubic tests pass.')
    print(f'247: genus={surface.genus}; cusps={len(surface.cusps)}; Hecke={prime}; '
          f'period denominator={denominator}; index P={index}; rank coboundaries={rank}; local divisors={divisors}.')
    print('C: H1(Gamma,P_H)=0: direct period/coboundary result downstairs, prime-to-3 transfer upstairs; '
          'the signed 2-Sylow is just global sign.')
    planted = LIB['result'](4, [[1, -1]], [[0, 2, 1]], 2)
    check(planted == (4, 1, [(2, [2])]), 'planted involution undetected')
    print('Control: swap on the index-four congruence lattice gives H1=C2.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--mutate', choices=('galois', 'degree'))
    try:
        run(parser.parse_args().mutate)
    except (ValueError, KeyError, OSError) as error:
        raise SystemExit(f'REFUSED: {error}') from error
