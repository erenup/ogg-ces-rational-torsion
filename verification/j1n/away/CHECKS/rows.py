"""Compute split reductions and stable cusp classes from signed primitive rows."""

from itertools import count, islice
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path
from sys import argv


LINEAR = run_path(str(Path(__file__).with_name('linear.py')))
FAREY = LINEAR['BASE']
need = FAREY['need']
prime = FAREY['BASE']['is_prime']
IDENTITY = (1, 0, 0, 1)
ROWS = {
    '25-5': (25, 5, 1, None, (11, 31, 41), 'smaller-field'),
    '46-23': (46, 23, 1, 3, (47, 277), 'first-place-only'),
    '35-5': (35, 5, 1, 7, (11,), 'erase-diamond'),
    '32-4': (32, 4, 1, 3, (5,), 'triple-orbits'),
    '15-5-5': (15, 5, 5, 3, (11,), 'nonunit-cover'),
    '15-15-3': (15, 15, 3, 13, (31,), 'split-only-at-mark'),
}


def phi(modulus):
    return sum(gcd(unit, modulus) == 1 for unit in range(1, modulus + 1))


def compact(curve, matrices):
    (columns, boundary), _ = curve.operator(matrices)
    need(not any(map(any, boundary)), 'operator does not preserve compact cycles')
    return FAREY['transpose'](columns)


def apply_mod(matrix, columns, modulus):
    return [[entry % modulus for entry in row] for row in LINEAR['matmul'](matrix, columns)]


def stable(curve, field, mutation):
    probes = list(islice((test for test in count(curve.level + 1, curve.level) if prime(test)), 2))
    denominator, numerators = LINEAR['periods'](curve, probes[0])
    need((denominator, numerators) == LINEAR['periods'](curve, probes[1]), 'period lifts differ')
    raw = [[0] + [entry % denominator for entry in row] for row in numerators]
    conductor = 1 if mutation == 'smaller-field' else field
    units = [unit for unit in range(curve.level) if gcd(unit, curve.level) == 1 and (unit - 1) % conductor == 0]
    need(len(units) * phi(conductor) == phi(curve.level), 'incomplete coefficient group')
    perm = [curve.permutation(unit) for unit in units]
    orbits = sorted({tuple(sorted({action[site] for action in perm})) for site in range(len(curve.cusps))})
    need(orbits[0] == (0,) and sorted(site for orbit in orbits for site in orbit) == list(range(len(curve.cusps))), 'not a cusp partition with rational origin')
    columns = [[sum(row[site] for site in orbit) % denominator for orbit in orbits[1:]] for row in raw]
    if mutation == 'triple-orbits':
        columns = [[3 * entry % denominator for entry in row] for row in columns]
    factors = LINEAR['invariant_factors'](columns, denominator)
    print('period primes', *probes, '; geometric denominator', denominator, '; conductor used', conductor,
          '; cusps', len(curve.cusps), '; orbits', len(orbits), '; stable factors', factors)
    return denominator, columns, factors


def primary(number, ell):
    part = 1
    while number % ell == 0:
        number //= ell
        part *= ell
    return part


def run(name, mutation):
    level, field, mark, ell, probes, control = ROWS[name]
    need(mutation in ('', control), 'unrecognized mutation for row')
    need(level % field == field % mark == 0, 'incorrect level divisibility')
    if ell is not None:
        need(prime(ell) and gcd(ell, field * phi(field)) == 1, 'primary test outside the stated range')
    cover = mark * (ell if mutation == 'nonunit-cover' else 1)
    if ell is not None:
        need(gcd(cover, ell) == 1, 'cover degree is not invertible on the primary group')
    source = level * mark
    curve = FAREY['Symbols'](source)
    print('N M d ell', level, field, mark, ell or 'all', '; source level', source, 'genus', curve.genus,
          '; degree to component', cover, '; [K:Q(zeta_d)]', phi(field) // phi(mark))
    identity = compact(curve, [(*IDENTITY, 1)])
    need(identity == [[int(row == column) for column in range(2 * curve.genus)] for row in range(2 * curve.genus)], 'nonintegral compact basis')
    lower = stable(curve, field, mutation) if name in ('25-5', '32-4') else None
    if mutation == 'first-place-only':
        probes = probes[:1]
    if mutation == 'split-only-at-mark':
        probes = (7,)
    orders = {}
    for probe in probes:
        need(prime(probe) and source % probe and probe != ell, 'bad prime or residue characteristic for the primary test')
        need((probe - 1) % field == 0, 'place does not split over the stated field')
        diamond = (probe, 0, 0, probe)
        if mutation == 'erase-diamond':
            need(compact(curve, [(*diamond, 1)]) == identity, 'discarded diamond is nontrivial on compact cycles')
        matrices = [(*matrix, 1) for matrix in FAREY['heilbronn'](probe)] + [(*diamond, -1), (*IDENTITY, -probe)]
        operator = compact(curve, matrices)
        if lower:
            need(not any(map(any, apply_mod(operator, lower[1], lower[0]))), 'split Hecke rule moves an orbit divisor class')
        square = abs(LINEAR['determinant_bareiss'](operator))
        points = isqrt(square)
        need(points > 0 and points ** 2 == square, 'point-count determinant is not a positive square')
        orders[probe] = points
        print('r', probe, 'points', points, *(('residue', points % ell) if ell else ()))
    bound = gcd(*orders.values())
    factors = lower[2] if lower else []
    if ell is None:
        need(all(gcd(*(value for other, value in orders.items() if other != probe)) % probe != 0 for probe in orders), 'residue characteristic affects its own bound')
        need(bound == prod(factors), 'stable cusp order does not attain the split-count gcd')
        print('all primes: gcd = stable order', bound, '; factors', factors)
    else:
        parts = [primary(value, ell) for value in factors if value % ell == 0]
        need(primary(bound, ell) == prod(parts), 'split reductions leave a larger primary upper bound')
        print('primary upper = stable lower', prod(parts), '; invariant factors', parts)


if __name__ == '__main__':
    try:
        need(len(argv) in (2, 3) and argv[1] in ROWS, 'supply a listed row and at most its named mutation')
        run(argv[1], argv[2] if len(argv) == 3 else '')
    except ValueError as error:
        print('REFUSED:', error)
        raise SystemExit(2)
