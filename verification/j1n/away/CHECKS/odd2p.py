"""Question on J_1(2p) over Q(zeta_p) at p = 11 and 13: odd point counts at split primes."""

from math import isqrt
from pathlib import Path
from runpy import run_path
from sys import argv


LINEAR = run_path(str(Path(__file__).with_name('linear.py')))
FAREY = LINEAR['BASE']
need = FAREY['need']
prime = FAREY['BASE']['is_prime']
IDENTITY = (1, 0, 0, 1)
CASES = ((11, 67), (13, 521))
CONTROLS = {
    'level-14': ((7, 29),),
    'nonsplit-prime': ((11, 31),),
}


def compact(curve, matrices):
    (columns, boundary), _ = curve.operator(matrices)
    need(not any(map(any, boundary)), 'operator does not preserve compact cycles')
    return FAREY['transpose'](columns)


def count(p, r):
    level = 2 * p
    need(p > 2 and prime(p) and prime(r) and level % r, 'bad prime or level')
    need((r - 1) % level == 0, 'prime does not split completely in Q(zeta_p)')
    curve = FAREY['Symbols'](level)
    identity = compact(curve, [(*IDENTITY, 1)])
    need(identity == [[int(row == column) for column in range(2 * curve.genus)] for row in range(2 * curve.genus)],
         'nonintegral compact basis')
    diamond = (r, 0, 0, r)
    need(compact(curve, [(*diamond, 1)]) == identity, 'diamond operator is nontrivial on compact cycles')
    matrices = [(*matrix, 1) for matrix in FAREY['heilbronn'](r)] + [(*diamond, -1), (*IDENTITY, -r)]
    square = abs(LINEAR['determinant_bareiss'](compact(curve, matrices)))
    points = isqrt(square)
    need(points > 0 and points ** 2 == square, 'point-count determinant is not a positive square')
    print('p', p, '; level', level, 'genus', curve.genus, '; r', r, 'points', points, 'parity', points % 2)
    need(points % 2 == 1, 'point count is even')


def run(mutation):
    need(mutation in ('', *CONTROLS), 'unrecognized mutation')
    for p, r in CONTROLS.get(mutation, CASES):
        count(p, r)
    print('odd counts at split primes, so no point of order 2 over Q(zeta_p) for p in', [p for p, _ in CASES])


if __name__ == '__main__':
    try:
        need(len(argv) in (1, 2), 'supply at most one named mutation')
        run(argv[1] if len(argv) == 2 else '')
    except ValueError as error:
        print('REFUSED:', error)
        raise SystemExit(2)
