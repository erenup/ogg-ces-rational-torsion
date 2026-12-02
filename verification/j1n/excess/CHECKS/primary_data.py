"""Finite primary label groups and degrees for norm reductions, computed from residues."""

from functools import lru_cache
from math import gcd, prod


def need(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(None)
def primes(level):
    residual, divisor, result = level, 2, []
    while divisor * divisor <= residual:
        if residual % divisor == 0:
            result.append(divisor)
            while residual % divisor == 0:
                residual //= divisor
        divisor += 1
    return tuple(result + ([residual] if residual > 1 else []))


def extend(level, group, generator):
    if generator in group:
        return group
    power, result = generator, set(group)
    while power not in group:
        result.update(power * member % level for member in group)
        power = power * generator % level
    return frozenset(result)


def generated(level, generators):
    group = frozenset([1 % level])
    for generator in (-1 % level, *generators):
        group = extend(level, group, generator)
    return group


def subgroups(level):
    sign = generated(level, ())
    cyclic = {}
    for unit in range(level):
        if gcd(unit, level) == 1:
            cyclic.setdefault(extend(level, sign, unit), unit)
    queue, found = [sign], {sign}
    for group in queue:
        for unit in cyclic.values():
            bigger = extend(level, group, unit)
            if bigger not in found:
                queue.append(bigger)
                found.add(bigger)
    return queue


def image(group, modulus):
    return frozenset(member % modulus for member in group)


def sylow_sign(level, group, prime):
    foreign = len(group)
    while foreign % prime == 0:
        foreign //= prime
    return extend(level, frozenset(pow(member, foreign, level) for member in group), -1 % level)


def coordinates(level, group):
    values = {member * member % level: 0 for member in group}
    basis = []
    for member in sorted(group):
        if member not in values:
            step = 1 << len(basis)
            values.update({key * member % level: step | old for key, old in values.items()})
            basis.append(member)
    need(set(values) == set(group), 'incomplete square quotient')
    return basis, values


@lru_cache(None)
def counts(level, group):
    if level <= 5:
        return 1, 1, 1
    basis, vectors = coordinates(level, group)
    roots = [vectors[member] for member in group if (member * member + 1) % level == 0]
    labels = {(weight, mask) for weight in range(4) for mask in range(1 << len(basis))
              if (mask & vectors[-1 % level]).bit_count() % 2 == weight % 2
              and all(weight % 2 == 0 and (mask & root).bit_count() % 2 == weight // 2 for root in roots)}
    conductors = [prime for prime in primes(level) if prime > 2]
    power = 2
    while level % (2 * power) == 0:
        conductors.append(power)
        power *= 2
    relations = {(0, 0)}
    for modulus in conductors:
        folded = len({min(unit % modulus, -unit % modulus) for unit in group})
        mask = 0
        for bit, member in enumerate(basis):
            if modulus % 2:
                value = pow(member, folded, modulus)
                need(value in (1, modulus - 1), 'odd sign undefined')
                sign = value != 1
            elif modulus == 2:
                sign = (member - 1) // 2 % 2
            else:
                value = pow(member, folded, 2 * modulus)
                need(value in (1, modulus - 1, 2 * modulus - 1, modulus + 1), 'even sign undefined')
                sign = value in (2 * modulus - 1, modulus + 1)
            mask |= int(sign) << bit
        relations = {((weight + multiple * folded) % 4, character ^ (mask if multiple % 2 else 0))
                     for weight, character in relations for multiple in range(4)}
    need(relations <= labels and len(labels) % len(relations) == 0, 'bad label quotient')
    binary = len(labels) // len(relations)
    exponent = 4 if any((2 * weight % 4, 0) not in relations for weight, _ in labels) else min(binary, 2)
    cubic = (level % 2 == 1 and level % 9 != 0 and
             all(len(image(group, prime)) % 3 == 0 for prime in primes(level) if prime != 3) and
             not any((member * member + member + 1) % level == 0 for member in group))
    return binary, exponent, 3 if cubic else 1


def ambient_index(level, group):
    numerator = level * level
    for prime in primes(level):
        numerator = numerator // (prime * prime) * (prime * prime - 1)
    need(numerator % len(group) == 0, 'nonintegral index')
    return numerator // len(group)


def degree(level, group, target, projected):
    top, bottom = ambient_index(level, group), ambient_index(target, projected)
    need(top % bottom == 0, 'nonintegral map degree')
    return top // bottom


def validate_map(level, group, target, prime):
    projected = image(group, target)
    index = degree(level, group, target, projected)
    need(index % prime != 0, 'map degree divisible by torsion prime')
    source, dest = counts(level, group), counts(target, projected)
    need((source[:2] == dest[:2] if prime == 2 else source[2] == dest[2]), 'primary labels changed')
    return index


def main():
    norm_tests, fixed_tests, rows399 = 0, 0, []
    for level in (*range(1, 101), 119, 133, 147, 171, 195, 255, 399):
        for group in subgroups(level):
            source = counts(level, group)
            for prime in (2, 3):
                smaller = sylow_sign(level, group, prime)
                dest = counts(level, smaller)
                need(len(group) // len(smaller) % prime != 0, 'bad Sylow degree')
                need((source[:2] == dest[:2] if prime == 2 else source[2] == dest[2]), 'Sylow counts differ')
                fixed_tests += 1
                for factor in primes(level):
                    target = level // factor
                    if degree(level, group, target, image(group, target)) % prime:
                        validate_map(level, group, target, prime)
                        norm_tests += 1
            if level == 399 and source[2] == 3:
                rows399.append(validate_map(399, group, 133, 3))
    print('admissible one-prime forgetful maps, fixed-level Sylow comparisons:', norm_tests, fixed_tests)
    need(len(rows399) == 10, 'wrong number of cubic groups at 399')
    print('399 -> 133, all ten cubic rows by degree:', sorted(rows399))
    group = generated(7081, [44])
    result = counts(7081, group)
    need(result == (4, 4, 3), 'wrong labelled group at 7081')
    print('7081, <sign,44>: binary order/exponent, cubic order:', result)
    for level, generator, target, prime in [(133, 4, 7, 3), (85, 2, 5, 2)]:
        group = generated(level, [generator])
        try:
            validate_map(level, group, target, prime)
        except ValueError as error:
            need(str(error) == 'map degree divisible by torsion prime', 'wrong degree refusal')
            need(counts(level, group)[2 if prime == 3 else 0] > 1, 'control has no excess')
            need(counts(target, image(group, target))[2 if prime == 3 else 0] == 1, 'control loses no excess')
            print('REJECT deleting a nonremovable prime:', level, target, prime)
        else:
            raise ValueError('accepted a nonunit norm degree')


if __name__ == '__main__':
    main()
