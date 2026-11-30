"""Rational unit characters in prime-degree diamond steps through level 195."""

from itertools import product
from math import gcd
from sys import argv


def need(condition, message):
    if not condition:
        raise ValueError(message)


def fold(unit, level):
    return min(unit % level, -unit % level)


def extend(level, group, unit):
    powers = [1 % level]
    current = fold(unit, level)
    while current not in group:
        powers.append(current)
        current = fold(current*unit, level)
    return frozenset(fold(left*right, level) for left, right in product(group, powers)), len(powers)


def subgroups(level):
    units = {fold(value, level) for value in range(level) if gcd(value, level) == 1}
    start = frozenset({fold(1, level)})
    queue, generators = [start], {start: ()}
    for group in queue:
        for unit in sorted(units-group):
            bigger, degree = extend(level, group, unit)
            if bigger not in generators and all(degree % div for div in range(2, degree) if div*div <= degree):
                generators[bigger] = (*generators[group], unit)
                queue.append(bigger)
    return generators


def lattice(rows, size):
    work = [row[:] for row in rows]
    for col in range(size):
        for pos in range(col+1, len(work)):
            while work[pos][col]:
                quotient = work[col][col]//work[pos][col]
                work[col], work[pos] = work[pos], [left-quotient*right for left, right in zip(work[col], work[pos])]
        if work[col][col] < 0:
            work[col] = [-entry for entry in work[col]]
        need(work[col][col] > 0, 'period lattice rank')
    return work[:size]


def contains(basis, target):
    vector = list(target)
    for pos, row in enumerate(basis):
        quotient, remainder = divmod(vector[pos], row[pos])
        if remainder:
            return False
        vector = [left-quotient*right for left, right in zip(vector, row)]
    return not any(vector)


def signs(level, group, tests):
    labels = set(range(1, level//2+1))
    lifts = [test if test % 2 else test+level for test in tests]
    need(all(gcd(lift, 2*level) == 1 for lift in lifts), 'odd diamond lifts')
    moduli = [12, gcd(2, level)*level, *[2]*len(tests)]
    rows = [[period if col == pos else 0 for col in range(len(moduli))] for pos, period in enumerate(moduli)]
    while labels:
        first = min(labels)
        orbit = {fold(first*unit, level) for unit in group}
        need(orbit <= labels, 'orbit partition')
        labels -= orbit
        rows.append([len(orbit), sum(index**2 for index in orbit),
                     *(sum(lift*index//level for index in orbit) % 2 for lift in lifts)])
    return lattice(rows, len(moduli))


def generated(*units):
    result = {1}
    for unit in units:
        result, _ = extend(195, result, unit)
    return result


def example(perturb):
    step, flip = 187, 181
    base = generated(step, flip)
    upper, companion = generated(step), generated(step**2, flip)
    need((len(base), len(upper), len(companion)) == (8, 4, 4) and upper != companion, 'effective groups')
    def verify(coeffs, group, turns):
        need(sum(coeffs.values()) % 12 == 0 and sum(pos**2*val for pos, val in coeffs.items()) % 195 == 0, 'unit criterion')
        for unit in group:
            need(all(coeffs.get(fold(pos*unit, 195), 0) == val for pos, val in coeffs.items()), 'unit exponent invariance')
        for unit, expected in turns:
            lift = unit % 195
            lift += 0 if lift % 2 else 195
            need(sum(val*(pos*lift//195) for pos, val in coeffs.items()) % 2 == expected, 'unit sign')
    power = 390 if perturb else 195
    verify({39: power, 15: -power}, companion, [(-1, 0), (step**2, 0), (flip, 1)])
    verify({39: 195, 78: 195, 65: 390}, base, [(-1, 0), (step, 1), (flip, 0)])
    basis = signs(195, base, (step, flip))
    masks = [(first, second) for first, second in product(range(2), repeat=2) if contains(basis, (0, 0, first, second))]
    need(masks == [(0, 0), (1, 0)], 'base character image')
    return masks


def scan(omit):
    total, below, missing = 0, 0, []
    for level in range(1, 196):
        groups = subgroups(level)
        branch = {fold(1+val, level) for val in range(level) if val**2 % level == 0}
        branch |= {fold(val, level) for val in range(level) if (val**2+1) % level == 0}
        if omit:
            branch = set()
        for group, tests in groups.items():
            steps = [sub for sub in groups if len(group) == 2*len(sub) and sub < group and not (group-sub) & branch]
            if not steps:
                continue
            basis = signs(level, group, tests)
            total += len(steps)
            below += (level < 195)*len(steps)
            for sub in steps:
                if not contains(basis, [0, 0, *(int(test not in sub) for test in tests)]):
                    missing.append((level, sub, group))
    expected = {(195, generated(*upper), generated(*lower)) for upper, lower in
                [((8,), (8,14)), ((47,), (8,14)), ((2,), (2,7)), ((4,7), (2,7))]}
    need((below, total) == (756, 804) and len(missing) == 4 and set(missing) == expected, 'exhaustive signed step list')
    return below, total, len(missing)


if __name__ == '__main__':
    need(argv[1:] in ([], ['--wrong-sign'], ['--omit-ramification']), 'unknown control')
    masks = example(argv[1:] == ['--wrong-sign'])
    before, through, count = scan(argv[1:] == ['--omit-ramification'])
    print('base unit characters on (187,181), as bits:', masks)
    print('second cover: restriction and full kernel signs verified, including w=-1 on both units')
    print(f'levels 1..194: {before} etale double steps, no failures')
    print(f'levels 1..195: {through} etale double steps; {count} failures, all at 195')
