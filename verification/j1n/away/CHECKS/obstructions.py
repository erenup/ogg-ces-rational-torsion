"""Exact divisor, torsion-class and binomial obstructions to scalar transport."""

from collections import Counter
from math import factorial
from pathlib import Path
from runpy import run_path
from sys import argv


ROWS = run_path(str(Path(__file__).with_name('rows.py')))
FAREY, LINEAR, need = (ROWS[key] for key in ('FAREY', 'LINEAR', 'need'))
key = FAREY['BASE']['canonical_cusp']


def hecke(mutation):
    def discrepancy(cusp):
        top, down = cusp
        inverse = pow(2, -1, 5)
        result = Counter({key(inverse * top, down, 5): 1})
        result[key(top, 2 * down, 5)] += 2
        result[key(inverse * top, 2 * down, 5)] -= 1
        result[key(top, down, 5)] -= 2
        return result
    divisor = discrepancy((0, 1))
    divisor.subtract(discrepancy((1, 0)))
    terms = sorted((point, coeff) for point, coeff in divisor.items() if coeff)
    need(terms == [((0, 1), -1), ((0, 2), 1)], 'divisor discrepancy')
    print('N=M=5 r=2: (T-D-2)([0,1]-infinity)', terms)
    curve = FAREY['Symbols'](13)
    den, periods = LINEAR['periods'](curve, 53)
    need((den, periods) == LINEAR['periods'](curve, 79), 'inconsistent periods at level 13')
    raw = [[0] + [entry % den for entry in row] for row in periods]
    maps = [(*matrix, 1) for matrix in FAREY['heilbronn'](2)]
    diamond = (2, 0, 0, 2, 1)
    def action(matrices, columns):
        return ROWS['apply_mod'](ROWS['compact'](curve, matrices), columns, den)
    perm = curve.permutation(pow(2, -1, 13))
    inv = curve.permutation(2)
    conjugated = [[row[site] for site in perm] for row in raw]
    term = action([diamond], conjugated)
    corrected = [[(left + 2 * row[site]) % den for left, site in zip(first, inv, strict=True)]
                 for first, row in zip(term, raw, strict=True)]
    need(corrected == action(maps, raw), 'twisted rule fails on cusp columns')
    wrong = action(maps + [(2, 0, 0, 2, -1), (1, 0, 0, 1, -2)], raw)
    vector = [row[curve.cusp_index[key(0, 1, 13)]] for row in wrong]
    need(den == 19 and any(vector), 'the stable cusp does not witness the untwisted error')
    if mutation == 'force-untwisted':
        need(not any(vector), 'untwisted Hecke rule moves the stable cusp class')
    print('N=M=13 r=2: untwisted numerator', vector, 'mod', den, '; twisted identity on all', len(curve.cusps), 'cusp columns')


def scalar():
    constant, linear = 1, 0
    for offset in range(5):
        constant, linear = -offset * constant - linear, constant - (offset + 1) * linear
    need(all((root ** 2 + root + 1) % 5 for root in range(5)), 'prime is not inert')
    need((constant % 5, linear % 5) != (0, 0) and factorial(5) % 25 != 0, 'wrong binomial valuation')
    print('K=Q(zeta_3), ell=5: falling factorial coefficients mod 5', (constant % 5, linear % 5), '; v_5(binomial(zeta_3,5))=-1')


if __name__ == '__main__':
    try:
        need(argv[1:] in ([], ['force-untwisted']), 'unknown diagnostic mutation')
        scalar()
        hecke(argv[1] if len(argv) == 2 else '')
    except ValueError as error:
        print('REFUSED:', error)
        raise SystemExit(2)
