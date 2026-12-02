"""Primary norm reductions, with primitive-row degree and rational-order controls."""

from csv import DictReader
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
SF = run_path(str(HERE / 'principal.py'))
need, primes = SF['need'], SF['prime_divisors']


def group(level, generators):
    return SF['generate'](level, (-1, *generators)) if level > 1 else (0,)


def projection(source, target):
    return tuple(sorted({value % target for value in source}))


def part(number, prime):
    need(number > 0, 'primary part of zero')
    result = 1
    while number % prime == 0:
        result *= prime
        number //= prime
    return result


def primitive_count(level):
    return prod((prime**2-1)*(part(level, prime)//prime)**2 for prime in primes(level))


def degree(level, source, target):
    need(level % target == 0, 'not a divisibility map')
    image = projection(source, target)
    result, remainder = divmod(primitive_count(level)*len(image), primitive_count(target)*len(source))
    need(result > 0 and not remainder, 'nonintegral curve degree')
    return result


def primitive_fibre(level, source, target):
    image = projection(source, target)
    numerator = sum(gcd(gcd(horizontal, vertical), level) == 1 for horizontal in range(0, level, target)
                    for unit in image for vertical in range(unit, level, target))
    count, remainder = divmod(numerator, len(source))
    need(not remainder, 'primitive fibre not a union of free orbits')
    return count


def base(level, source, prime):
    if prime == 2:
        binary = part(level, 2)
        return (binary if binary >= 4 else 1)*prod(value for value in primes(level) if value != 2)
    need(prime == 3 and level % 2 and level % 9, 'cubic formula is already zero')
    core = prod(value for value in primes(level) if value != 3)
    image = projection(source, core)
    erase = 1
    for value in primes(core):
        if value % 3 == 1:
            other = core//value
            axis_order = sum((unit-1) % other == 0 for unit in image)
            if axis_order % part(value-1, 3) == 0:
                erase *= value
    return core//erase


def certify(count, prime, upper_order, lower_order):
    need(gcd(count, prime) == 1, 'degree not a unit at this prime')
    need(part(upper_order, prime) == part(lower_order, prime), 'surjectivity not certified')


def standard_controls():
    rows = {}
    with SF['SURVEY'].open() as source:
        for line in DictReader(source, delimiter='\t'):
            level = int(line['N'])
            gens = tuple(map(int, line['H_generators'].split(',')))
            need(gens[0] == -1 and line['E'] in ('-', '2', '3'), 'unexpected survey encoding')
            key = level, group(level, gens[1:])
            need(key not in rows, 'duplicate subgroup in survey')
            rows[key] = int(line['E']) if line['E'] != '-' else 1
    need(len(rows) == 4446, 'incomplete survey')
    for prime in (2, 3):
        tested = changed = nonzero = changed_nonzero = subgroup_changes = 0
        for (level, members), order in rows.items():
            primary = {pow(value, len(members)//part(len(members), prime), level) for value in members}
            smaller = tuple(sorted(primary | {-value % level for value in primary}))
            need((level, smaller) in rows and len(members) % len(smaller) == 0, 'missing signed Sylow subgroup')
            certify(len(members)//len(smaller), prime, rows[level, smaller], order)
            subgroup_changes += len(members) != len(smaller)
            if prime == 3 and (level % 2 == 0 or level % 9 == 0):
                need(order % 3 != 0, 'supposed absent cubic part is nonzero')
                continue
            target = base(level, members, prime)
            key = target, projection(members, target)
            need(key in rows, 'missing actual projected subgroup')
            certify(degree(level, members, target), prime, order, rows[key])
            tested += 1
            changed += level != target
            nonzero += order % prime == 0
            changed_nonzero += level != target and order % prime == 0
        print('survey prime, tested, level changed, nonzero, nonzero changed:', prime, tested, changed, nonzero, changed_nonzero)
        print('signed Sylow transfers, prime, tested, subgroup changed:', prime, len(rows), subgroup_changes)


def crt(prime_list, coordinates):
    level = prod(prime_list)
    value = sum(entry*(level//prime)*pow(level//prime, -1, prime) for prime, entry in zip(prime_list, coordinates)) % level
    need(tuple(value % prime for prime in prime_list) == coordinates, 'incorrect CRT lift')
    return value


def tested_fibre(level, gens, target, prime, expected):
    members = group(level, gens)
    count = degree(level, members, target)
    need(primitive_fibre(level, members, target) == count == expected, 'incorrect primitive-row degree')
    print('fibre N M ell degree unit:', level, target, prime, count, gcd(count, prime) == 1)
    return count


def rejected(message, function, *args):
    try:
        function(*args)
    except ValueError as error:
        need(str(error) == message, 'unexpected rejection')
        print('rejected:', message)
    else:
        raise ValueError('did not reject: '+message)


def main():
    standard_controls()
    for level, gens, target, prime in ((170, (43,), 85, 2), (399, (4,), 133, 3), (425, (3,), 85, 2), (931, (4,), 133, 3)):
        members = group(level, gens)
        need(base(level, members, prime) == target, 'wrong primary base')
        tested_fibre(level, gens, target, prime, degree(level, members, target))
    prime_list = (7, 19, 13, 31)
    genlist = tuple(crt(prime_list, entry) for entry in ((4, 4, 1, 1), (1, 1, 3, 1), (1, 1, 1, 5)))
    level = prod(prime_list)
    members = group(level, genlist)
    need(base(level, members, 3) == 133 and not any((value**2+value+1) % level == 0 for value in members), 'incorrect four-prime core')
    tested_fibre(level, genlist, 133, 3, 17920)
    prime_list = (7, 19, 37)
    level = prod(prime_list)
    genlist = tuple(crt(prime_list, entry) for entry in ((2, 4, 1), (1, 1, 10)))
    members = group(level, genlist)
    need(base(level, members, 3) == level, 'improperly peeled a coupled or undersized Sylow')
    rejected('degree not a unit at this prime', certify, tested_fibre(level, genlist, 133, 3, 456), 3, 3, 3)
    rejected('degree not a unit at this prime', certify, degree(160, group(160, (3, 13)), 80), 2, 2, 2)
    members = group(133, (4,))
    wrong = (7**2-1)//len(projection(members, 7))
    need(wrong == 8, 'local projection control changed')
    rejected('incorrect primitive-row degree', tested_fibre, 133, (4,), 19, 3, wrong)
    tested_fibre(133, (4,), 19, 3, 48)
    rejected('surjectivity not certified', certify, 3, 2, 4, 2)


if __name__ == '__main__':
    main()
