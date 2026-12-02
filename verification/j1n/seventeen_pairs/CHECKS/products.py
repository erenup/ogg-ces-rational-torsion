"""Exact normalized Siegel products on the rational-infinity model of X_1(18)."""

from collections import Counter
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
OLD = run_path(str(HERE / 'packet_system.py'))
need = OLD['need']
LEVEL = 18
SCALE = 12 * LEVEL ** 2
BASE = (1, 0)
NAMES = ('(1,0)', '(0,1)')


def lift(cusp):
    top, lower = cusp
    if cusp == BASE:
        return 1, 0, 0, 1
    if not lower:
        lower = LEVEL
    if gcd(top, lower) != 1:
        top += gcd(lower, LEVEL)
    last = pow(top, -1, lower) if lower != 1 else 0
    return top, (top * last - 1) // lower, lower, last


def eta_square(matrix):
    top, side, lower, last = matrix
    need(top * last - side * lower == 1, 'nonunimodular chart')
    if lower == 0:
        return (top * side + (6 if top == -1 else 0)) % 12
    step = top // lower
    return (step - 3 + eta_square((lower, last, step * lower - top, step * last - side))) % 12


def chart(powers, matrix):
    top, side, lower, last = matrix
    root = eta_square(matrix) * (SCALE // 12) * sum(powers.values())
    factors = Counter()
    total = 0
    width = LEVEL // gcd(lower, LEVEL)
    for (left, right), power in powers.items():
        shift_x, num_x = divmod(left * top + right * lower, LEVEL)
        shift_y, num_y = divmod(left * side + right * last, LEVEL)
        total += width * power * (LEVEL ** 2 + 6 * num_x * (num_x - LEVEL))
        root += power * ((shift_x * shift_y + shift_x + shift_y + 1) * (SCALE // 2)
                         + (shift_y * num_x - shift_x * num_y) * (SCALE // (2 * LEVEL))
                         + 6 * num_y * (num_x - LEVEL))
        if num_x == 0:
            need(num_y != 0, 'zero Siegel index')
            factors[num_y] += power
    need(total % SCALE == 0, 'nonintegral cusp order')
    return total // SCALE, root % SCALE, factors


def pack(root, factors):
    exponents = {}
    for order in (2, 3, 6, 9, 18):
        values = {factors[idx] for idx in range(1, LEVEL) if LEVEL // gcd(idx, LEVEL) == order}
        need(len(values) == 1, 'cyclotomic norm packet split')
        exponents[order] = values.pop()
    need(root % (SCALE // 6) == 0, 'leading coefficient not in K')
    return (root // (SCALE // 6)) % 6, exponents[2], exponents[3] + exponents[9]


def normalized(powers, matrix):
    _, base_root, base_factors = chart(powers, lift(BASE))
    order, root, factors = chart(powers, matrix)
    relative = {idx: factors[idx] - base_factors[idx] for idx in range(1, LEVEL)}
    return order, pack((root - base_root) % SCALE, relative)


def multiply(left, right):
    top, side, lower, last = left
    first, second, third, fourth = right
    return top * first + side * third, top * second + side * fourth, lower * first + last * third, lower * second + last * fourth


def inverse(matrix):
    top, side, lower, last = matrix
    return last, -side, -lower, top


def transformations(powers):
    unit = lift(BASE)
    generators = ((0, -1, 1, 0), (1, 1, 0, 1))
    key = lambda matrix: OLD['signed'](*matrix[2:], LEVEL)
    reps = {key(unit): unit}
    queue = [unit]
    base_chart = chart(powers, unit)
    for rep in queue:
        for change in generators:
            other = multiply(rep, change)
            coset = key(other)
            if coset not in reps:
                reps[coset] = other
                queue.append(other)
            loop = multiply(other, inverse(reps[coset]))
            top, side, lower, last = loop
            need(key(loop) == key(unit), 'Schreier loop not in signed Gamma1')
            need(all(powers.get(((left * top + right * lower) % LEVEL, (left * side + right * last) % LEVEL), 0) == value
                     for (left, right), value in powers.items()), 'moving product labels')
            need(chart(powers, loop) == base_chart, 'nontrivial Siegel character')
    need(len(queue) == 108, 'incomplete signed coset graph')
    need(all(powers.get((left, 7 * right % LEVEL), 0) == value for (left, right), value in powers.items()),
         'normalized expansion not fixed by Gal(Q(zeta18)/K)')
    return 2 * len(queue)


def products(multiplier):
    labels, cycles, divisors = OLD['geometry'](LEVEL)
    pivots = OLD['PIVOTS']
    cusps = [cusp for cusp in OLD['EXPECTED_CUSPS'] if cusp != BASE]
    matrix = [[divisors[cusp][idx] for idx in pivots] for cusp in cusps]
    result = []
    for name in NAMES:
        target = dict(zip(OLD['EXPECTED_CUSPS'], OLD['target_vector'](OLD['read_representatives']()[name], OLD['EXPECTED_CUSPS'])))
        coefficients = OLD['solve_square'](matrix, [multiplier * target[cusp] for cusp in cusps])
        need(all(sum(row[idx] * value for idx, value in zip(pivots, coefficients)).denominator == 1
                 for row in cycles), 'nonintegral logarithmic winding')
        exps = [value * SCALE for value in coefficients]
        need(all(value.denominator == 1 for value in exps), 'nonintegral product exponent')
        lookup = {labels[idx]: int(value) for idx, value in zip(pivots, exps)}
        powers = {(first, second): power for first in range(LEVEL) for second in range(LEVEL)
                  if (power := lookup.get(OLD['label'](first, second, LEVEL), 0)) and (first or second)}
        orders = {cusp: chart(powers, lift(cusp))[0] for cusp in OLD['EXPECTED_CUSPS']}
        need(orders == {cusp: multiplier * value for cusp, value in target.items()}, 'direct Bernoulli divisor')
        result.append((name, lookup, powers, orders))
    return result


def cube_class(coefficient):
    root, twos, threes = coefficient
    return ((-root - threes) % 3, twos % 3, 2 * threes % 3)


if __name__ == '__main__':
    for name, lookup, powers, orders in products(28):
        print(name, lookup)
        for cusp in OLD['EXPECTED_CUSPS']:
            if cusp[1] % 3 == 0:
                order, coeff = normalized(powers, lift(cusp))
                print(cusp, order, coeff, cube_class(coeff))
