"""Repair of the native representatives, horizontal tests and cubic norm exclusion."""

from fractions import Fraction
from functools import reduce
from itertools import product
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
LOCAL = run_path(str(HERE / 'tate_units.py'))
UNIT = LOCAL['UNITS']
OLD, need = UNIT['OLD'], UNIT['need']
Deferred = run_path(str(HERE / 'deferred.py'))['Deferred']
PLANE, BASE, PUSH = (Deferred('plane.py', key) for key in (None, 'BASE', 'PUSH'))
ETA = run_path(str(HERE / 'eta_identity.py'))
CUSPS = OLD['EXPECTED_CUSPS']
EULER = {(0, 6): -6, (0, 12): -6}
ZERO = (0, 0, 0)


def action(matrix, vector, modulus):
    return tuple(sum(coeff * value for coeff, value in zip(row, vector, strict=True)) % modulus for row in matrix)


def delta(matrix, vector, modulus):
    return tuple((entry - initial) % modulus for entry, initial in zip(action(matrix, vector, modulus), vector, strict=True))


def order(vector, modulus):
    return modulus // reduce(gcd, vector, modulus)


def lift_row(values, orbits):
    coeffs = [0] * len(orbits)
    for column, coeff in zip((0, 1, 2, 4, 7, 8, 11), (6, 6, 6, values[3], values[4], values[5], values[7]), strict=True):
        coeffs[1 + column] = coeff
    coeffs[0] = -sum(coeff * len(orbit) for coeff, orbit in zip(coeffs, orbits, strict=True))
    return expand(coeffs, orbits)


def expand(coeffs, orbits):
    divisor = [None] * sum(map(len, orbits))
    for orbit, coeff in zip(orbits, coeffs, strict=True):
        for idx in orbit:
            need(divisor[idx] is None, 'overlapping cusp orbits')
            divisor[idx] = coeff
    need(sum(divisor) == 0, 'source divisor degree')
    return divisor


def project(vector, denominator, scalar):
    ratios = [Fraction(243 * ((scalar * entry) % denominator), denominator) for entry in vector]
    need(all(value.denominator == 1 for value in ratios), 'prime-to-3 component not killed')
    return tuple(map(int, ratios))


def repair():
    bound = BASE['ROWS']['native'](3, 18)
    need(bound[6:8] == (20253807, 20253807) and bound[-2] == 9 * bound[6], 'all-prime index bound')
    print('full index bound recomputed: divides 9, hence prime-to-3 equality.')
    source, _, native, points, ann = PLANE['plane']()
    target = BASE['SYMBOLS']['Surface'](18, (1, 17))
    deck, permutation = PUSH['path_action'](source, (3, 1, 0, 3))
    push, fibers = PUSH['path_action'](source, (3, 0, 0, 1), target)
    orbits, generators = source.orbits(3)
    target_orbits, target_generators = target.orbits(3)
    den, raw, _, factors, _, fixed = BASE['ROWS']['cusp_data'](source, 3, orbits, generators)
    target_den, target_raw, *_ = BASE['ROWS']['cusp_data'](target, 3, target_orbits, target_generators)
    need((den, target_den) == (189, 21) and fixed == prod(factors) == 20253807, 'full compact lattices')
    need(factors == [3, 3, 3, 3, 63, 63, 63] and PUSH['size'](native) == 59049, 'native cusp factors')
    need(tuple(sorted(target.cusps)) == CUSPS, 'target cusp keys')
    ordered = [target.cusps.index(cusp) for cusp in CUSPS]
    need(tuple(tuple(target.cusps[idx] for idx in orbit) for orbit in target_orbits) == OLD['ORBIT_GROUPS'], 'target Galois orbits')
    verified = {}
    for name, vals in OLD['read_representatives']().items():
        key = tuple(map(int, name[1:-1].split(',')))
        vector = lift_row(vals, orbits)
        pushed = [sum(coeff for coeff, dest in zip(vector, fibers, strict=True) if dest == idx) for idx in range(16)]
        need([pushed[idx] for idx in ordered] == OLD['target_vector'](vals, CUSPS), 'source push-divisor mismatch')
        actual = action(raw, vector, den)
        projected = project(actual, den, 28)
        expected = delta(deck, points[key], 243)
        need(projected == expected and BASE['membership'](ann, projected), 'corrected class is not the candidate')
        second = action(deck, projected, 243)
        third = action(deck, second, 243)
        need(all((left + mid + right) % 243 == 0 for left, mid, right in zip(projected, second, third)), 'nonzero deck norm')
        image = action(target_raw, pushed, target_den)
        need(action(push, projected, 243) == (0,) * 4 and all(28 * value % target_den == 0 for value in image), 'nonprincipal repaired push')
        orders = order(actual, den), order(projected, 243), order(image, target_den)
        need(orders == ((63, 9) if key[0] else (21, 3)) + ((1 if key == (2, 0) else 7),), 'source/target class order')
        if key == (1, 0):
            BASE['expect_reject']('use e=1 on the full source', lambda: project(actual, den, 1), 'prime-to-3 component not killed')
        verified[key] = tuple(28 * pushed[idx] for idx in ordered)
        print(f'project {name}: orders [D], c, [push D] = {orders}; [28D]=delta(v), N(c)=push(c)=0')
    control = expand([-len(orbits[1]), 1] + [0] * (len(orbits) - 2), orbits)
    original = project(action(raw, control, den), den, 28)
    known = delta(deck, original, 243)
    need(order(original, 243) == 9 and order(known, 243) == 3 and BASE['membership'](ann, original), 'trivial control class')
    moved = [0] * len(control)
    for idx, dest in enumerate(permutation):
        moved[dest] += 28 * control[idx]
        moved[idx] -= 28 * control[idx]
    need(project(action(raw, moved, den), den, 1) == known and all(sum(value for value, dest in zip(moved, fibers) if dest == idx) == 0
         for idx in range(16)), 'positive control is not a literal deck difference')
    orbit_size = {idx: len(orbit) for orbit in orbits for idx in orbit}
    for orbit in target_orbits:
        for idx in orbit:
            cusp = target.cusps[idx]
            local = [orbit_size[src] for src, dest in enumerate(fibers) if dest == idx]
            branch = gcd(18, cusp[1]) in (9, 18)
            need(local == ([len(orbit)] if branch else [len(orbit)] * 3), 'nonsplit residue field at cusp')
    return verified


def eta_data(exps, level):
    return (sum(exps.values()), sum(step * power for step, power in exps.items()),
            sum(level // step * power for step, power in exps.items()),
            prod(Fraction(step) ** power for step, power in exps.items()))


def radicands():
    alternate = {1: -6, 3: 3, 6: 9, 9: -3, 18: -3}
    root = {3: -2, 9: 1, 18: 3, 27: -1, 54: -1}
    need(eta_data(alternate, 18) == (0, -24, -72, 64) and eta_data(root, 54) == (0, -24, -24, 4), 'eta unit congruences')
    need({3 * step: val for step, val in alternate.items()} == {step: 3 * val for step, val in root.items()}, 'new radicand identity')
    needs = {1: -3, 2: 0, 3: 3, 6: 6, 9: -2, 18: -1}
    for dtype, expected in needs.items():
        width = 18 // dtype
        actual = sum(Fraction(width * gcd(dtype, step) ** 2 * power, 24 * step) for step, power in alternate.items())
        need(actual == expected, 'new radicand cusp order')
    ETA['check_kummer_generator']()
    print('alternative eta unit verified, eigenvalue zeta3^-1, cusp orders:', needs)


def combine(factors):
    return tuple(sum(weight * row[slot] for weight, row in factors) % 3 for slot in range(3))


def cusps(products, corrected):
    all_rows, table = [], []
    header, saved = OLD['parse_tsv'](HERE / 'cusp_orders.tsv')
    need(header == ['cusp', 'type', 'ord_f', 'ord_w1', 'ord_w2', 'lc_f', 'lc_w1', 'lc_w2', 'residue', 'fiber'] and len(saved) == len(CUSPS), 'cusp TSV shape')
    for name, lookup, powers, orders in products:
        need(UNIT['transformations'](powers) == 216, 'group generators')
        key = tuple(map(int, name[1:-1].split(',')))
        need(tuple(orders[cusp] for cusp in CUSPS) == corrected[key], 'product not the repaired push')
        print('Siegel exponents', name, list(lookup.values()))
    need(UNIT['transformations'](EULER) == 216, 'control character')
    for cusp, reference in zip(CUSPS, saved, strict=True):
        matrix = UNIT['lift'](cusp)
        top, side, lower, last = matrix
        dtype = gcd(cusp[1], 18)
        width = 18 // dtype
        ctrl_order = UNIT['chart'](EULER, matrix)[0]
        need(ctrl_order == Fraction(width * (3 - gcd(dtype, 3) ** 2), 6), 'eta/Siegel control order')
        if dtype % 3:
            need(ctrl_order > 0, 'f not 27 at cubic orbit')
            all_rows.append((cusp, dtype, 0, products[0][3][cusp], products[1][3][cusp], 'split; f(P)=27'))
            cells = (f'{cusp[0]},{cusp[1]}', dtype, 0, products[0][3][cusp], products[1][3][cusp], 27, '-', '-', '0', 'split')
            need(list(reference.values()) == list(map(str, cells)), 'cubic cusp TSV row')
            continue
        m = -width
        alpha = (3 * (UNIT['eta_square'](matrix) - UNIT['eta_square']((top, 3 * side, lower // 3, last))) % 6, 0, 0)
        need(alpha == ZERO and UNIT['normalized'](EULER, matrix) == (m, alpha), 'radicand and control leading terms')
        entries = [UNIT['normalized'](record[2], matrix) for record in products]
        rows = [combine(((m, UNIT['cube_class'](coeff)), (-order_, UNIT['cube_class'](alpha)))) for order_, coeff in entries]
        need(rows == ([(0, 1, 0)] * 2 if dtype == 9 else [ZERO] * 2), 'unexpected horizontal row')
        residue = '-k' if dtype == 18 else ('-2k+(a+b)[2]' if dtype == 9 else '0')
        cells = (f'{cusp[0]},{cusp[1]}', dtype, m, entries[0][0], entries[1][0], 1,
                 *[','.join(map(str, entry[1])) for entry in entries], residue, 'ramified' if m % 3 else 'split')
        need(list(reference.values()) == list(map(str, cells)), 'rational cusp TSV row')
        table.append((m, *rows))
        all_rows.append((cusp, dtype, m, entries[0][0], entries[1][0], f'lc1={entries[0][1]}; lc2={entries[1][1]}; '
                         f'residue={m}*k+{rows[0]}*a+{rows[1]}*b; '+('ramified' if m % 3 else 'split')))
    need(len(table) == 10 and sum(row[2] for row in all_rows) == -27, 'horizontal row count')
    for row in all_rows:
        print('cusp=%s d=%d ord(f,w1,w2)=(%d,%d,%d) %s' % row)
    surviving = set()
    for key in product(range(3), repeat=2):
        for kappa in product(range(3), repeat=3):
            if all(combine(((multiplier, kappa), (key[0], first), (key[1], second))) == ZERO for multiplier, first, second in table):
                need(kappa == ZERO, 'different scalar at a branch cusp')
                surviving.add(key)
    need(surviving == {(0, 0), (1, 2), (2, 1)}, 'wrong horizontal kernel')
    print('S_res (tame residues everywhere; full conditions at all cusps) =', sorted(surviving), '; kappa=1 mod cubes.')


def tame(alpha, beta, m, n, sign=True, inverse=True):
    factor = -1 if sign and (m * n) % 2 else 1
    return factor * beta ** m * alpha ** (-n if inverse else n)


def controls(products, value, image):
    alpha, beta = Fraction(2), Fraction(-2)
    need(tame(alpha, beta, -1, -1) == tame(alpha / 5, beta / 5, -1, -1) == 1, 'Steinberg residue/change of chart')
    BASE['expect_reject']('missing tame sign', lambda: need(tame(alpha, beta, -1, -1, sign=False) == 1, 'wrong exact tame symbol'), 'wrong exact tame symbol')
    BASE['expect_reject']('inverted leading denominator', lambda: need(tame(alpha, beta, -1, -1, inverse=False) == 1, 'noncube 1/4'), 'noncube 1/4')
    corrupt = products[0][2].copy()
    corrupt[(0, 6)] += 1
    BASE['expect_reject']('change one Siegel exponent', lambda: UNIT['chart'](corrupt, UNIT['lift'](UNIT['BASE'])), 'nonintegral cusp order')
    BASE['expect_reject']('declare wild value a norm', lambda: need(value in image, 'outside exact norm image'), 'outside exact norm image')
    print('positive: nonzero order-3 class delta(E), norm(h-3)=u; all cusp and both local tests pass.')


def main():
    need(OLD['digest'](OLD['DIVISOR_FILE']) == OLD['EXPECTED_DIVISOR_DIGEST'], 'changed ETA representatives')
    corrected = repair()
    radicands()
    products = UNIT['products'](28)
    cusps(products, corrected)
    value, image = LOCAL['local'](products, EULER)
    controls(products, value, image)
    print('S=0. Native torsion at (3,18) is C3^4 x C63^3, order 20253807.')


if __name__ == '__main__':
    main()
