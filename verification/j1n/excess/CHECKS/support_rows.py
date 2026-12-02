from argparse import ArgumentParser
from itertools import permutations, product
from math import gcd, lcm, prod
from pathlib import Path
from runpy import run_path


SUPPORT = run_path(str(Path(__file__).with_name('support.py')))
ROWS = (
    ('A', (19, 73, 127), ((1, 1, 3), (0, 3, 0))),
    ('B', (7, 19, 73, 199), ((0, 1, 1, 1), (1, 0, 3, -3))),
    ('C', (13, 19, 43), ((1, 1, 0), (0, 0, 1))),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def factors(values, moduli):
    return lcm(*(modulus // gcd(value, modulus) for value, modulus in zip(values, moduli, strict=True)))


def test_row(name, primes, words, mutation, reverse):
    data = [SUPPORT['local'](prime) for prime in primes]
    lengths = tuple(length for length, _, _ in data)
    size = len(primes)
    indices = range(size)
    bases = [next(value for value, exponent in logs.items() if exponent == 1) for _, _, logs in data]
    generators = tuple(tuple(pow(base, tame * (degree * pow(tame, -1, length) % length), prime)
                             for prime, base, (length, tame, _), degree in zip(primes, bases, data, word, strict=True))
                       for word in words)
    kernel = {tuple((word_x * first + word_y * second) % length
                    for word_x, word_y, length in zip(*words, lengths, strict=True))
              for first, second in product(range(9), range(3))}
    require(all(tuple(logs[value] % length for (_, _, logs), value, length in zip(data, generator, lengths)) ==
                tuple(degree % length for degree, length in zip(word, lengths)) and
                all(pow(value, length, prime) == 1 for value, length, prime in zip(generator, lengths, primes))
                for generator, word in zip(generators, words)), 'not the specified pure Sylow lifts')
    shifts = tuple(data[target][2][primes[source] % primes[target]] % lengths[target]
                   for source, target in permutations(indices, 2))
    if mutation == 'order':
        shifts = (0,) + shifts[1:]
    require(all(shifts) and all(pow(primes[source], data[target][1], primes[target]) != 1
                                for source, target in permutations(indices, 2)), 'lost a directed scalar')
    projections = tuple(len({point[pos] for point in kernel}) for pos in indices)
    require(len(kernel) == 27 and max(factors(point, lengths) for point in kernel) == 9 and
            min(projections) >= 3 and len(kernel) < prod(projections), 'wrong test subgroup')
    roots = {point for point in kernel if factors(point, lengths) <= 3}
    require(not any(all(point) for point in roots), 'simultaneous cubic root')
    deletions = tuple(any(all(point[pos] for pos in indices if pos != deleted) and
                          all(3 * point[pos] % lengths[pos] == 0 for pos in indices if pos != deleted)
                          for point in kernel) for deleted in indices)
    require(name != 'B' or all(deletions), 'four-kernel cover is not minimal')
    print(f'{name}: n={prod(primes)} primes={primes} pure CRT generators={generators} (+global sign); '
          f'ambient={lengths}, images={projections}, |S|=27, exp=9; directed shifts={shifts}; '
          f'root after deleting each prime={deletions}', flush=True)
    dimension, rank, order, _, smith, image = SUPPORT['evaluate'](primes, generators, reverse)
    require(order == 27 and rank == dimension // 27 and image in (1, 3), 'bad row evaluation')
    print(f'{name}: rank L={dimension}; rank fixed={rank}; orbit Smith valuations={smith}; |I3|={image}', flush=True)
    if image == 3:
        raise RuntimeError('GENUINE CUBIC COUNTEREXAMPLE ' + name)


def main():
    parser = ArgumentParser()
    parser.add_argument('--reverse', action='store_true')
    parser.add_argument('--mutate', choices=('order', 'root'))
    options = parser.parse_args()
    for name, primes, words in ROWS:
        if name == 'A' and options.mutate == 'root':
            words = ((1, 1, 1), (0, 3, 0))
        test_row(name, primes, words, options.mutate, options.reverse)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        raise SystemExit(f'REFUSED: {error}') from error
