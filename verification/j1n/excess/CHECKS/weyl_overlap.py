import argparse
import csv
from functools import lru_cache
from math import gcd
from pathlib import Path


def need(truth, message):
    if not truth:
        raise ValueError(message)


def prime_powers(number):
    left = number
    result = {}
    divisor = 2
    while divisor * divisor <= left:
        while left % divisor == 0:
            result[divisor] = result.get(divisor, 1) * divisor
            left //= divisor
        divisor += 1
    if left > 1:
        result[left] = left
    return result


def extend(level, subgroup, generator):
    need(gcd(generator, level) == 1, 'nonunit generator')
    power = generator % level
    elements = set(subgroup)
    while power not in subgroup:
        elements.update(member * power % level for member in subgroup)
        power = power * generator % level
    return frozenset(elements)


def signed(level, generators):
    subgroup = frozenset({1 % level, -1 % level})
    for generator in generators:
        subgroup = extend(level, subgroup, generator)
    return subgroup


def signed_groups(level):
    units = {value for value in range(1, level) if gcd(value, level) == 1}
    entry = signed(level, ())
    seen = {entry}
    pending = [entry]
    while pending:
        subgroup = pending.pop()
        yield subgroup
        remaining = units - subgroup
        while remaining:
            generator = min(remaining)
            enlarged = extend(level, subgroup, generator)
            remaining -= {member * generator % level for member in subgroup}
            if enlarged not in seen:
                pending.append(enlarged)
                seen.add(enlarged)


def cubic(level, group):
    return (level > 5 and level % 2 and level % 9 != 0
            and all(len({value % prime for value in group}) % 3 == 0
                    for prime in prime_powers(level) if prime != 3)
            and all((value * value + value + 1) % level for value in group))


def census():
    rows = set()
    for level in range(6, 401):
        if level % 2 == 0 or level % 9 == 0:
            continue
        primes = set(prime_powers(level)) - {3}
        if any(prime % 3 != 1 for prime in primes):
            continue
        for subgroup in signed_groups(level):
            if cubic(level, subgroup):
                rows.add((level, subgroup))
    return rows


def comparison(rows, mutation):
    path = Path(__file__).with_name('data') / 'survey.tsv'
    reference = {}
    with path.open(encoding='utf-8', newline='') as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            factors = row['E']
            if factors == '-' or not any(int(factor) % 3 == 0 for factor in factors.split(',')):
                continue
            level = int(row['N'])
            generators = tuple(int(value) for value in row['H_generators'].split(','))
            key = level, signed(level, generators)
            need(key not in reference, 'duplicate reference group')
            reference[key] = generators[1:]
    if mutation == 'census':
        reference.pop(next(iter(reference)))
    need(set(reference) == rows, 'bounded census differs')
    return reference


def index(level, group):
    count = 1
    for prime, power in prime_powers(level).items():
        count *= power ** 2 - (power // prime) ** 2
    need(count % len(group) == 0, 'nonintegral congruence index')
    return count // len(group)


def bernoulli(numerator, denominator):
    residue = numerator % denominator
    return 6 * residue * residue - 6 * residue * denominator + denominator * denominator


@lru_cache(None)
def relations(prime, other, mutation):
    size = prime * other
    need(prime * sum(bernoulli(coord, prime) for coord in range(prime))
         == prime ** 2, 'pure constant relation')
    for coord in range(other):
        mixed = prime * sum(bernoulli(other * shift + prime * coord, size)
                            for shift in range(prime)) - bernoulli(prime * coord, size)
        multiplier = 1 if mutation == 'frobenius' else prime
        axis = prime ** 2 * (bernoulli(multiplier * coord, other) - bernoulli(coord, other))
        need(axis == mixed, 'mixed distribution lost the scalar Frobenius')


@lru_cache(None)
def local_orbits(prime, unit, other):
    inverse = pow(unit, -1, prime)
    remaining = {(first, second) for first in range(prime) for second in range(prime)
                 if first or second}
    lengths = []
    while remaining:
        start = next(iter(remaining))
        point = start
        length = 0
        while True:
            need(point in remaining, 'local orbit collision')
            remaining.remove(point)
            first, second = point
            image = (unit * first % prime, inverse * second % prime)
            swapped = (second, -first % prime)
            need((image[1], -image[0] % prime) == (inverse * swapped[0] % prime, unit * swapped[1] % prime),
                 'coordinate swap does not conjugate to inverse')
            need((other * swapped[0] % prime, other * swapped[1] % prime)
                 == (other * second % prime, -(other * first) % prime), 'scalar and swap do not commute')
            point = image
            length += 1
            if point == start:
                break
        lengths.append(length)
    need(len(set(lengths)) == 1 and lengths[0] % 3 == 0, 'short local orbit')
    return lengths[0], len(lengths)


def certificate(level, generators, mutation):
    group = signed(level, generators)
    need(cubic(level, group), 'row does not carry the cubic label')
    primes = sorted(set(prime_powers(level)) - {3})
    need(len(primes) == 2, 'row requires another proof')
    first, second = primes
    reduced = first * second
    projected = frozenset(member % reduced for member in group)
    need(cubic(reduced, projected), 'cubic test failed downstairs')
    degree, remainder = divmod(index(level, group), index(reduced, projected))
    if mutation == 'degree' and level != reduced:
        degree *= 3
    need(remainder == 0 and degree % 3 != 0, 'forgetful degree not prime to three')
    order = 1
    while len(projected) % (3 * order) == 0:
        order *= 3
    sylow = {member for member in projected if pow(member, order, reduced) == 1}
    need(len(sylow) == order, 'incorrect Sylow cardinality')
    generator = next((member for member in sorted(sylow) if pow(member, order // 3, reduced) != 1), None)
    need(generator is not None, 'the tested Sylow is not cyclic')
    powers = [pow(generator, exponent, reduced) for exponent in range(order)]
    need(set(powers) == sylow, 'generator misses a Sylow element')
    relations(first, second, mutation)
    relations(second, first, mutation)
    left, left_orbits = local_orbits(first, generator % first, second)
    right, right_orbits = local_orbits(second, generator % second, first)
    full_size = left * right // gcd(left, right)
    need(full_size == order and (first * first - 1) * (second * second - 1)
         == full_size * left_orbits * right_orbits * gcd(left, right), 'mixed CRT orbit cardinalities')
    need((left - 1) % 2 == (right - 1) % 2 == 0, 'sign folding shortened an odd orbit')
    kernels = [exponent for exponent, member in enumerate(powers)
               if member % first == 1 or member % second == 1]
    characters = [label for label in range(order) if all(label * exponent % order == 0 for exponent in kernels)]
    need(len(characters) == gcd(left, right), 'wrong mixed relation obstruction')
    inverse_exponents = {pow(member, -1, reduced): exponent for exponent, member in enumerate(powers)}
    fixed = []
    for label in characters:
        values = [label * exponent % order for exponent in range(order)]
        action = values if mutation == 'weyl' else [label * inverse_exponents[member] % order for member in powers]
        if action == values:
            fixed.append(label)
    need(fixed == [0], 'nonzero Weyl-fixed obstruction character')
    return reduced, degree, order, left, right, full_size, len(characters), len(fixed)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutate', choices=('census', 'weyl', 'frobenius', 'degree'))
    mutation = parser.parse_args().mutate
    rows = census()
    reference = comparison(rows, mutation)
    need(len(rows) == 26 and sum(level % 3 != 0 for level, subgroup in rows) == 16, 'bounded coverage')
    print('N; generators (besides -1); reduced level; degree; |S|; lengths p,q,pq; |H1(S,R+)|; fixed order; excluded weights mod 3')
    tests = sorted(((level, reference[level, subgroup]) for level, subgroup in rows))
    for level, generators in tests + [(949, (33,)), (7081, (44,)), (931, (3,)), (2527, (3,))]:
        reduced, degree, order, left, right, full_size, obstruction, fixed = certificate(level, generators, mutation)
        print(f'{level}; {",".join(map(str, generators))}; {reduced}; {degree}; {order}; '
              f'{left},{right},{full_size}; {obstruction}; {fixed}; 1,2')
    need(not cubic(91, signed(91, (2, 3))) and not cubic(49, signed(49, (3,))), 'elliptic controls')
    print('PASS: 16 two-prime rows + 10 norm transfers at 399; 2 named rows; 2 prime-power controls; 2 zero-label controls.')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, KeyError) as error:
        raise SystemExit(f'REFUSED: {error}') from error
