"""Primitive roots and CRT generators of the groups at the five further cubic keys of STATEMENT.md section 6.

Usage: python3 -I -B row_generators.py [--mutate residue]

The logarithms of support.py (its function local) are taken to the least primitive root of each prime. For each of
the keys A, B, C (support_rows.py), D (strata.py) and E (transfer_four.py) this program prints the primes, these
roots, the lengths of the local 3-Sylow subgroups, the generators of the log subgroup and, as residues at the primes,
the pure Sylow lifts that generate the group together with -1. It checks that
  - the residues at A, B, C are those printed in outputs/support_rows.normal.out;
  - the group at D is the plane (x, y, x+y, x-y) mod 9: 81 elements, each projection onto Z/9, no element with all
    coordinates of exact order 3; and each of its four primes is a cube and not a ninth power modulo each of the
    others, so that every logarithm of one of them at another lies in 3Z/9 for any choice of primitive roots;
  - the two axes at E are those printed in outputs/transfer_four.normal.out.
Standard library only. With --mutate residue one expected residue is changed and the comparison must refuse.
"""
from argparse import ArgumentParser
from itertools import permutations
from math import prod
from pathlib import Path
from re import search
from runpy import run_path


HERE = Path(__file__).resolve().parent
SUPPORT = run_path(str(HERE / 'support.py'))
KEYS = (
    ('A', (19, 73, 127), ((1, 1, 3), (0, 3, 0))),
    ('B', (7, 19, 73, 199), ((0, 1, 1, 1), (1, 0, 3, -3))),
    ('C', (13, 19, 43), ((1, 1, 0), (0, 0, 1))),
    ('D', (73, 1801, 11251, 17569), ((1, 0, 1, 1), (0, 1, 1, -1))),
    ('E', (13, 19, 43, 61), ((1, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def lifts(primes, words):
    data = [SUPPORT['local'](prime) for prime in primes]
    roots = tuple(next(value for value, exponent in logs.items() if exponent == 1) for _, _, logs in data)
    lengths = tuple(length for length, _, _ in data)
    residues = []
    for word in words:
        residue = []
        for prime, root, (length, tame, logs), degree in zip(primes, roots, data, word, strict=True):
            value = pow(root, tame * (degree * pow(tame, -1, length) % length), prime)
            require(logs[value] % length == degree % length and pow(value, length, prime) == 1, 'not a pure Sylow lift')
            residue.append(value)
        residues.append(tuple(residue))
    return roots, lengths, tuple(residues)


def crt(residues, primes):
    level = prod(primes)
    total = 0
    for residue, prime in zip(residues, primes, strict=True):
        cofactor = level // prime
        total += residue * cofactor * pow(cofactor, -1, prime)
    return total % level


def generated(moduli, generators):
    zero = tuple(0 for _ in moduli)
    seen = {zero}
    frontier = [zero]
    while frontier:
        following = []
        for point in frontier:
            for generator in generators:
                image = tuple((a + b) % m for a, b, m in zip(point, generator, moduli, strict=True))
                if image not in seen:
                    seen.add(image)
                    following.append(image)
        frontier = following
    return seen


def stored_generators(name):
    text = (HERE / 'outputs' / 'support_rows.normal.out').read_text()
    match = search(r'^%s: n=\d+ primes=\([\d, ]+\) pure CRT generators=(\(\([\d, ()]+\)\)) ' % name, text, flags=8)
    require(match is not None, 'no generators of %s in the stored output of support_rows.py' % name)
    return tuple(tuple(int(x) for x in part.split(',')) for part in match[1].strip('()').split('), ('))


def run(mutation):
    for name, primes, words in KEYS:
        roots, lengths, residues = lifts(primes, words)
        line = (f'{name}: n={prod(primes)} primes={primes} least primitive roots={roots} lengths={lengths} '
                f'log generators={words} CRT residues={residues} (+global sign)')
        if name in 'ABC':
            expected = stored_generators(name)
            if mutation == 'residue' and name == 'A':
                expected = ((expected[0][0] + 1,) + expected[0][1:],) + expected[1:]
            require(residues == expected, 'the residues at %s are not those printed by support_rows.py' % name)
        if name == 'D':
            line += f'; integers modulo n={tuple(crt(residue, primes) for residue in residues)}'
        print(line)
        if name == 'D':
            group = generated(lengths, [tuple(x % m for x, m in zip(word, lengths)) for word in words])
            require(lengths == (9, 9, 9, 9) and len(group) == 81, 'the group at D is not a plane modulo 9')
            require(all(len({point[slot] for point in group}) == 9 for slot in range(4)), 'a projection at D is not onto Z/9')
            require(not any(all(value in (3, 6) for value in point) for point in group), 'an element of exact order 3 at every prime of D')
            require(all(pow(source, (target - 1) // 3, target) == 1 and pow(source, (target - 1) // 9, target) != 1
                        for source, target in permutations(primes, 2)), 'a prime of D is not a cube, or is a ninth power, modulo another')
            print('D: |S|=81; each of the four projections is onto Z/9; no element has all coordinates of exact order 3; '
                  'each prime is a cube and not a ninth power modulo each of the others (12 ordered pairs).')
        if name == 'E':
            text = (HERE / 'outputs' / 'transfer_four.normal.out').read_text()
            require(f'pure axes 43:{residues[1][2]}, 61:{residues[2][3]};' in text, 'the axes at E are not those printed by transfer_four.py')
            require(residues[0][:3] == lifts(primes[:3], ((1, 1, 0),))[2][0] and residues[0][3] == 1, 'the first generator at E is not that of C')
            print('E: the first generator is that of C with 1 at 61; the axes at 43 and at 61 are those printed by transfer_four.py.')
    print('PASS five keys')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--mutate', choices=('residue',))
    try:
        run(parser.parse_args().mutate)
    except (ValueError, KeyError, OSError) as error:
        raise SystemExit(f'REFUSED: {error}') from error
