"""Exact row table, using only the two upper vectors and generic Farey homology."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
MODEL = run_path(str(HERE / 'units.py'))
PLACES = run_path(str(HERE / 'residue.py'))
BASIS = run_path(str(HERE / 'deferred.py'))['Deferred']('coordinates.py')
one, root, need = (MODEL[key] for key in ('ONE', 'ROOT', 'need'))
as_eis, short, long = (MODEL[key] for key in ('as_eis', 'SHORT', 'LONG'))
alpha, beta, delta = (MODEL[key] for key in ('ALPHA', 'BETA', 'DIFF'))
lam = one - root
EXP = ((0,84,0,-12,40,26,-92,0,0,-14,46,0,-138,0,0,0,0,0,46),
       (84,0,0,0,28,20,-12,0,0,0,0,0,-120,60,0,0,-60,0,120))
FEXP = (-3,0,-2,1,1,2,2,0,0,0,0,0,0,0,0,0,0,0,0)
ETA_X = {1: 2, 2: -1, 3: -1, 6: 1, 9: 1, 18: -2}
ETA_S = {1: 3, 9: -3}
ETA_S2 = {2: 3, 18: -3}
ETA_F = {1: -6, 3: 3, 6: 9, 9: -3, 18: -3}
SLOTS = ((1, 0), (0, 1), (1, 2), (1, 3), (1, 6), (1, 9), (1, 12), (1, 15), (2, 9), (4, 9), (5, 0), (7, 0))


def eta_test(exps, level):
    character = prod(Fraction(index)**power for index, power in exps.items())
    need(sum(exps.values()) == 0 and not any(total % 24 for total in
         (sum(index * power for index, power in exps.items()),
          sum(level // index * power for index, power in exps.items()))) and
         all(isqrt(number)**2 == number for number in (character.numerator, character.denominator)), 'eta criterion')
    orders = tuple(sum(Fraction(level * power * gcd(cusp, index)**2,
                                24 * cusp * index * gcd(cusp, level // cusp)) for index, power in exps.items())
                   for cusp in (1, 2, 3, 6, 9, 18))
    return orders


def eta_lead(top, down, exps):
    lowright = pow(top, -1, down) if down > 1 else 1
    topright = (top * lowright - 1) // down
    phase, order, amplitude_squared = Fraction(0), Fraction(0), Fraction(1)
    for index, power in exps.items():
        common = gcd(index, down)
        first, third = index * top // common, down // common
        fourth = pow(first, -1, third) if third > 1 else 0
        second = (first * fourth - 1) // third
        dedekind = sum((Fraction(digit, third) - Fraction(1, 2)) *
                       (Fraction(digit * fourth % third, third) - Fraction(1, 2)) for digit in range(1, third))
        phase += power * (Fraction(first + fourth, 12 * third) - dedekind - Fraction(1, 4) +
                          Fraction(common * (fourth * index * topright - second * lowright), 12 * index))
        amplitude_squared *= Fraction(common, index)**power
        order += power * Fraction(common**2, 24 * index)
    return order, amplitude_squared, phase % 2


def coordinates():
    for exps, orders in [(ETA_X, (1,0,0,0,0,-1)), (ETA_S, (2,1,0,0,-2,-1)),
                         (ETA_S2, (1,2,0,0,-1,-2)), (ETA_F, (-3,0,1,2,-2,-1))]:
        need(eta_test(exps, 18) == orders, 'Ligozat orders')
    for down, square, angle in [(2,9,1), (3,12,Fraction(7,6)), (6,3,Fraction(7,6)), (9,4,1),
                                (12,3,Fraction(5,6)), (15,12,Fraction(5,6))]:
        need(eta_lead(1, down, ETA_X) == (0, square, angle), 'wrong labeled x value')
    for top, angle in [(1,Fraction(7,6)), (2,Fraction(5,6))]:
        need(eta_lead(top, 3, ETA_S) == (0, 27, angle), 'wrong labeled s branch')
    need(eta_lead(1, 3, ETA_X) != eta_lead(1, 15, ETA_X), 'lost conjugate eta phase')
    for slot in MODEL['BRANCH']:
        top, _ = SLOTS[slot]
        residue = pow(top, -1, 9)
        power = next(exponent for exponent in range(3) if residue in
                     {pow(7, exponent, 9), -pow(7, exponent, 9) % 9})
        need(MODEL['BRANCH'][slot] == power, 'wrong diamond at unramified x-fibre')
    for integer in range(1, 33):
        value = as_eis(integer)
        first, second = MODEL['fraction_values'](value)
        ratio, ratio2 = (first - alpha) / (first - beta), (second - alpha) / (second - beta)
        need(ratio == (value-long)**2*(value-short.conjugate())/((value-long.conjugate())**2*(value-short)),
             'incorrect factorization of r cubed')
        need(ratio2 == ratio * MODEL['factor_r'](value)**3, 'incorrect R/r')
        vcube = (value-long.conjugate())*(value-short.conjugate())/((value-long)*(value-short))
        need(vcube == ratio * ((value-long.conjugate())/(value-long))**3 and
             vcube - one == -3*delta*(value+2)/((value-long)*(value-short)), 'incorrect v or its unit shifts')
        need((first+9)**3/(first**2+9*first+27) ==
             (first-beta)*((first+9)/(first-beta))**3/ratio, 'wrong split presentation')
    minus_two = as_eis(-2)
    need(MODEL['factor_r'](minus_two) == root**2 and
         (minus_two-long.conjugate())/(minus_two-long) == root, 'wrong branch phases at -2')
    need(-3*delta/((minus_two-long)*(minus_two-short)) / 3 == delta/2, 'wrong v leading coefficient')
    need(-lam**3 == alpha-beta and lam**3 == beta-alpha and
         as_eis(12)*3**2/2**2 == as_eis(3)**3 and MODEL['fvalue'](as_eis(-3)) == -one,
         'horizontal cubic splitting witness')
    need(delta*(one-root)*(one-root**2) == lam**3, 'incorrect normalization for G')


def controls_before_candidates(control_push):
    MODEL['check_product'](FEXP, control_push)
    need(all(MODEL['branch_test'](slot, FEXP) == (0,0,0) for slot in MODEL['BRANCH']),
         'norm f failed at a ramified cusp')
    signature = MODEL['branch_signature']
    need(signature(-2, -one/2, -2, -one/2) == (0,0,0) and
         MODEL['signature']((-one/2)*(-one/2)) != (0,0,0), 'sign-control did not distinguish divide from multiply')
    need(signature(-1, one, -1, 2*one) != (0,0,0) and signature(-1, one, -1, 2*one/2) == (0,0,0),
         'scalar normalization insensitive')
    try:
        MODEL['check_product'](FEXP, [entry+int(idx == 0) for idx, entry in enumerate(control_push)])
    except ValueError as error:
        need(str(error) == 'wrong principal divisor', 'unexpected control rejection')
    else:
        raise ValueError('changed push accepted')
    print('cusp controls first: f=N(h) passes all six ramified and six split closed cusps; wrong sign/scalar/push rejected')


def inert_test(order, residual_norm):
    return order % 3 == 0 and residual_norm


def run(obtain=None):
    coordinates()
    interior = []

    def check_known_norm(control_push):
        controls_before_candidates(control_push)
        interior.append(PLACES['special'](MODEL))
        need(inert_test(0, True) and inert_test(3, True) and not inert_test(1, True) and not inert_test(0, False),
             'unramified valuation/residual norm errors')

    keys, rows, control_push = (BASIS['obtain'] if obtain is None else obtain)(check_known_norm)
    need(tuple(group[0] for group in keys) == SLOTS and [len(group) for group in keys] == MODEL['LENGTH'], 'wrong cusps')
    evaluate, = interior
    units = MODEL['columns']()
    need(len(units) == 19 and len(keys) == 12 and sum(map(len, keys)) == 16, 'incomplete unit/cusp list')
    print('unit order:', ', '.join(MODEL['NAMES']))
    for powers, target, expected in zip(EXP, rows, (one/3**30, one)):
        MODEL['check_product'](powers, target)
        leading = prod((coeff**power for (_,coeff),power in zip(MODEL['at_branch'](0)[1],powers)), start=one)
        need(leading == expected, 'wrong anchor')
        print('w exponents', powers, 'leading at infinity', str(leading))
    bexp = [int(idx == 4) - int(idx == 5) for idx in range(19)]
    gexp = [int(idx in (6,9,10,18)) for idx in range(19)]
    need(all((power-expected) % 3 == 0 for power, expected in zip(EXP[1], bexp)) and
         all((power-other-extra) % 3 == 0 for power, other, extra in zip(*EXP, gexp)), 'incorrect B or G class')
    altered = tuple(power + int(idx == 0) for idx, power in enumerate(EXP[1]))
    try:
        MODEL['check_product'](altered, rows[1])
    except ValueError as error:
        need(str(error) == 'wrong principal divisor', 'unexpected mutated exponent error')
    else:
        raise ValueError('changed exponent accepted')
    for idx, group in enumerate(keys):
        radord = sum(row[idx]*power for row, power in zip(units, FEXP))
        need(radord == control_push[idx], 'wrong radicand order')
        for cusp in group:
            print('divisor', cusp, 'orders f,w1,w2', radord, rows[0][idx], rows[1][idx])
    before, after = set(), set()
    print('pair | cusp columns in the printed closed-orbit order (S=split, other entries=v2 mod 3) | interior | both')
    for left, right in product(range(3), repeat=2):
        powers = [left*first + right*second for first, second in zip(*EXP)]
        signs = [MODEL['branch_test'](idx, powers) if idx in MODEL['BRANCH'] else None for idx in range(len(keys))]
        for idx, sign in enumerate(signs):
            if sign is not None:
                need(sign == ((0 if MODEL['XVAL'][idx] is None else (left+right) % 3),0,0), 'wrong K cube class')
        cusp_pass = all(sign is None or sign == (0,0,0) for sign in signs)
        unit_key, passed = evaluate(left, right)
        need(passed == (left == 0), 'interior table changed')
        if cusp_pass:
            before.add((left,right))
        if cusp_pass and passed:
            after.add((left,right))
        print(str(left)+str(right), ''.join('S' if sign is None else str(sign[0]) for sign in signs),
              unit_key, 'yes' if passed else 'no', 'yes' if (left,right) in after else 'no')
    need(before == {(0,0),(1,2),(2,1)} and after == {(0,0)}, 'survivor table')
    print('S_cusps =', sorted(before), '; S =', sorted(after))


if __name__ == '__main__':
    run()
