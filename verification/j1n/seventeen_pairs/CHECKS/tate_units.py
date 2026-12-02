"""Tate-chart cubic norms: exact unit jets and local Eisenstein norm images."""

from itertools import product
from functools import lru_cache
from math import gcd
from pathlib import Path
from runpy import run_path


UNITS = run_path(str(Path(__file__).resolve().with_name('products.py')))
need = UNITS['need']
ZERO = (0,) * 6
ONE = (1, 0, 0, 0, 0, 0)


def cyclo_product(left, right):
    work = [0] * 11
    for first, coeff in enumerate(left):
        for second, other in enumerate(right):
            work[first + second] += coeff * other
    for deg in range(10, 5, -1):
        work[deg - 3] += work[deg]
        work[deg - 6] -= work[deg]
    return tuple(work[:6])


@lru_cache(None)
def unity(exponent):
    if not exponent % 18:
        return ONE
    return cyclo_product(unity(exponent % 18 - 1), (0, 1, 0, 0, 0, 0))


def binomial(top, count):
    result = 1
    for step in range(1, count + 1):
        result = result * (top - step + 1) // step
    return result


def direct_jet(powers, precision):
    coeffs = [ONE] + [ZERO] * precision
    for step in range(1, 18 * precision + 1):
        divisor = gcd(18, step)
        degree = step // divisor
        if degree > precision:
            continue
        for residue in range(divisor):
            exponents = {powers.get((step % 18, idx), 0) for idx in range(residue, 18, divisor)}
            need(len(exponents) == 1, 'incomplete Euler packet')
            power = 2 * exponents.pop()
            factor = [tuple((-1) ** count * binomial(power, count) * value
                            for value in unity(residue * (18 // divisor) * count))
                      for count in range(precision // degree + 1)]
            coeffs = [tuple(map(sum, zip(*(cyclo_product(coeffs[idx - count * degree], factor[count])
                                          for count in range(idx // degree + 1)))))
                      for idx in range(precision + 1)]
    need(all(not any(row[idx] for idx in (1, 2, 4, 5)) for row in coeffs), 'direct jet not over K')
    return [(row[0] + row[3], row[3]) for row in coeffs]


def jets(powers, matrix, precision):
    top, side, lower, last = matrix
    stride = gcd(lower, 18)
    length = stride * precision
    roots = [ONE]
    for _ in range(18):
        roots.append(cyclo_product(roots[-1], (0, 1, 0, 0, 0, 0)))
    need(roots[-1] == ONE and len(set(roots)) == 18, 'bad cyclotomic arithmetic')
    derivatives = [[0] * 6 for _ in range(length + 1)]
    for step in range(1, length + 1):
        for horizontal in range(18):
            before = ((step * last - horizontal * lower) % 18, (horizontal * top - step * side) % 18)
            exponent = 2 * powers.get(before, 0)
            for multiple in range(1, length // step + 1):
                for slot, coeff in enumerate(roots[horizontal * multiple % 18]):
                    derivatives[step * multiple][slot] -= step * exponent * coeff
    series = [ONE]
    for degree in range(1, length + 1):
        numerator = tuple(map(sum, zip(*(cyclo_product(derivatives[step], series[degree - step])
                                         for step in range(1, degree + 1)))))
        need(all(entry % degree == 0 for entry in numerator), 'nonintegral Euler jet')
        series.append(tuple(entry // degree for entry in numerator))
    need(all(coeff == ZERO for idx, coeff in enumerate(series) if idx % stride), 'incorrect cusp width')
    result = []
    for coeff in series[::stride]:
        need(not any(coeff[idx] for idx in (1, 2, 4, 5)), 'local jet not defined over K')
        result.append((coeff[0] + coeff[3], coeff[3]))
    return result


def add(left, right):
    return tuple((entry + other) % 9 for entry, other in zip(left, right))


def mul(left, right):
    first, second = left
    third, fourth = right
    return (first * third - second * fourth) % 9, (first * fourth + second * third - second * fourth) % 9


def scale(coeff, pair):
    return tuple(coeff * entry % 9 for entry in pair)


def cube(pair):
    return mul(mul(pair, pair), pair)


def determinant_norm(first, second, third, parameter):
    rows = ((first, mul(third, parameter), mul(second, parameter)),
            (second, first, mul(third, parameter)), (third, second, first))
    result = (0, 0)
    for start in range(3):
        for direction in (-1, 1):
            value = mul(rows[0][start], mul(rows[1][(start + direction) % 3], rows[2][(start - direction) % 3]))
            result = add(result, scale(direction, value))
    return result


def evaluate(series, parameter):
    result = (0, 0)
    for coeff in reversed(series):
        result = add(coeff, mul(result, parameter))
    return result


def norms(parameter):
    digits = list(product(range(3), repeat=2))
    cubes = {entry: cube(entry) for entry in digits}
    square = mul(parameter, parameter)
    values = set()
    for first, second, third in product(digits, repeat=3):
        if sum(first) % 3 == 0:
            continue
        value = add(add(cubes[first], mul(parameter, cubes[second])), mul(square, cubes[third]))
        norm = add(value, scale(-3, mul(mul(first, second), mul(third, parameter))))
        need(norm == determinant_norm(first, second, third, parameter), 'cubic norm versus determinant')
        values.add(norm)
    need(len(values) == 18, 'wild unit norm index')
    return values


def local(basis, control):
    first, second = basis
    powers = {pair: first[2].get(pair, 0) - second[2].get(pair, 0) for pair in first[2].keys() | second[2].keys()}
    matrix = UNITS['lift'](UNITS['BASE'])
    need(first[3][UNITS['BASE']] - second[3][UNITS['BASE']] == -252, 'surviving q power')
    series = direct_jet(powers, 3)
    need(series == jets(powers, matrix, 3) == [(1, 0), (20, -168), (-13690, -17304), (-1038592, -321552)],
         'direct and logarithmic q-jets disagree')
    eta = direct_jet(control, 3)
    need(eta == jets(control, matrix, 3) == [(1, 0), (-12, 0), (54, 0), (-76, 0)], 'norm control eta jet')
    radicand = eta.copy()
    radicand[1] = (radicand[1][0] + 27, 0)
    need(all(entry[0] % 2 == 1 and entry[1] % 2 == 0 for entry in (series[0], eta[0], radicand[0])),
         'Tate q=2 residue')
    print('v|2, q=2: w*q^252, u*q, f*q all reduce to 1 in F4; invariant=0.')
    parameter = (1, 8)
    need(mul(cube(parameter), parameter) == (0, 0), 'lambda^4 is not zero mod 9')
    units = {entry for entry in product(range(9), repeat=2) if sum(entry) % 3}
    cubes = {cube(entry) for entry in units}
    image = norms(parameter)
    need(cubes <= image <= units and len(units) == 54, 'norm/cube containment')
    need(evaluate(radicand, parameter) in cubes and evaluate(eta, parameter) in cubes, 'radicand/control cube unit')
    generator = add((1, 0), cube(parameter))
    cosets = [{mul(value, unit) for unit in image} for value in ((1, 0), generator, mul(generator, generator))]
    need(set.union(*cosets) == units and sum(map(len, cosets)) == len(units), 'norm coset partition')
    value = evaluate(series, parameter)
    need(generator == (7, 3) and value == (0, 4) and value in cosets[2] and mul(value, value) in cosets[1],
         'wild obstruction or its inverse not reproduced')
    need(cube(value) in image and evaluate(eta, parameter) in image, 'positive wild controls')
    print('q^252*w at infinity, through q^3 in basis (1,zeta3):', series)
    print('v|3, q=lambda: q*f mod 9 =', evaluate(radicand, parameter), '; unit(w) mod 9 =', value)
    print('unit norms mod 9:', sorted(image))
    print('norm quotient power relative to 1+lambda^3: 2 (inverse: 1); Hilbert exponents for (w,f): 2,1.')
    return value, image


if __name__ == '__main__':
    local(UNITS['products'](28), {(0, 6): -6, (0, 12): -6})
