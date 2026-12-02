"""Exact Hecke-kernel screening for six intermediate curves."""

from argparse import ArgumentParser
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent


CASES = (
    ("target", 80, (-1, 3, 13), 2),
    ("target", 85, (-1, 2), 2),
    ("target", 133, (-1, 3), 3),
    ("control", 80, (-1, 3), 2),
    ("control", 85, (-1, 4), 2),
    ("target", 195, (-1, 8, 14), 2),
)


def subgroup(level, generators):
    result = (1 % level,)
    for generator in generators:
        result = adjoin(level, result, generator % level)
    return result


def good_primes(level, bound, primary):
    return [value for value in range(2, bound + 1)
            if value != primary and prime(value) and level % value]


def check_probes(level, primary, probes):
    need(probes and all(prime(value) and level % value and value != primary for value in probes),
         'invalid reduction prime for primary torsion')


def exact_div(numerator, denominator, reason):
    need(denominator > 0 and numerator % denominator == 0, reason)
    return numerator // denominator


def compose(left, right, modulus):
    columns = transpose(right)
    return [[sum(first * second for first, second in zip(row, column)) % modulus
             for column in columns] for row in left]


def primary_periods(curve, prime_value, power):
    splitter = next(value for value in range(curve.level + 1, 100 * curve.level, curve.level)
                    if prime(value))
    denominator, paths = CERT["periods"](curve, splitter)
    paths = [[0] + [entry % denominator for entry in row] for row in paths]
    primary_part, unit_part = 1, denominator
    while not unit_part % prime_value:
        primary_part *= prime_value
        unit_part = exact_div(unit_part, prime_value, 'primary denominator division')
    modulus = prime_value ** power
    need(modulus % primary_part == 0, "primary cusp denominator exceeds precision")
    scalar = exact_div(modulus, primary_part, 'primary precision division') * pow(unit_part, -1, modulus)
    return modulus, [[scalar * entry % modulus for entry in row] for row in paths]


def kernel(rows, prime_value, power, saturated=False):
    width = len(rows[0])
    exponents, _, basis = FAREY["diagonal"](rows, prime_value, power, track=True)
    if saturated:
        need(len(exponents) == width, "upper kernel not saturated at chosen precision")
    exponents.extend([power] * (width - len(exponents)))
    modulus = prime_value ** power
    columns = [[entry * prime_value ** (power - exponent) % modulus for entry in column]
               for column, exponent in zip(basis, exponents) if exponent]
    need(not columns or not any(map(any, compose(rows, transpose(columns), modulus))),
         "kernel vector not killed")
    need((FAREY["log_image"](transpose(columns), prime_value, power) if columns else 0)
         == sum(exponents), "kernel span order")
    return columns, [prime_value ** exponent for exponent in exponents if exponent]


def image_order(matrix, prime_value, power):
    return prime_value ** FAREY["log_image"](matrix, prime_value, power)


def quotient_basis(upper, lower, prime_value, power):
    modulus = prime_value ** power
    annihilator, _ = kernel(transpose(lower), prime_value, power)
    syndromes = compose(annihilator, transpose(upper), modulus)
    exponents, _, change = FAREY["diagonal"](syndromes, prime_value, power, track=True)
    representatives = compose(change[:len(exponents)], upper, modulus)
    sizes = [exact_div(modulus, prime_value ** exponent, 'quotient invariant division')
             for exponent in exponents]
    signatures = transpose(compose(annihilator, transpose(representatives), modulus))
    need([exact_div(modulus, gcd(modulus, *row), 'quotient generator order division')
          for row in signatures] == sizes,
         "incorrect order of quotient generators")
    return sizes, representatives


def order_prime_outside(upper, lower, raw, prime_value, power):
    modulus = prime_value ** power
    sizes, representatives = quotient_basis(upper, lower, prime_value, power)
    annihilator, _ = kernel(transpose(raw), prime_value, power)
    signatures = transpose(compose(annihilator, transpose(representatives), modulus))
    outside = 0
    for coefficients in product(range(prime_value), repeat=len(sizes)):
        if not any(coefficients):
            continue
        coordinates = [coefficient * exact_div(size, prime_value, 'socle coordinate division')
                       for coefficient, size in zip(coefficients, sizes)]
        if any(sum(value * entry for value, entry in zip(coordinates, column)) % modulus
               for column in zip(*signatures)):
            outside += 1
    return sizes, outside, prime_value ** len(sizes) - 1


def valuation(value, prime_value):
    exponent = 0
    while value % prime_value == 0:
        value = exact_div(value, prime_value, 'valuation division')
        exponent += 1
    return exponent


def factors_string(values):
    return ",".join(map(str, values)) or "1"


def analyze(label, level, generators, prime_value, bound):
    group = subgroup(level, generators)
    curve = Surface(level, group)
    power = 15 if prime_value == 2 else 11
    modulus, raw = primary_periods(curve, prime_value, power)
    orbits, galois_generators = curve.orbits(1)
    stable_matrix = orbit_matrix(raw, orbits)
    stable_factors = image(stable_matrix, modulus)
    stable_order = prod(stable_factors)
    stack = CERT["operator"](curve, [(-1, 0, 0, 1, 1), (1, 0, 0, 1, -1)])
    tested_primes = good_primes(level, bound, prime_value)
    check_probes(level, prime_value, tested_primes)
    reduction_orders = []
    for test_prime in tested_primes:
        operator = upper_operator(curve, test_prime)
        need(not any(map(any, OPERATORS["action"](operator, stable_matrix, modulus))),
             "Hecke operator loses a stable divisor")
        stack.extend(operator)
        determinant_value = abs(determinant(operator))
        reduction_order = isqrt(determinant_value)
        need(reduction_order ** 2 == determinant_value,
             "Frobenius determinant is not a square")
        need(reduction_order % stable_order == 0,
             "reduction order excludes stable divisors")
        reduction_orders.append(reduction_order)
    upper, upper_factors = kernel(stack, prime_value, power, saturated=True)
    upper_order = prod(upper_factors)
    geometric_order = image_order(raw, prime_value, power)
    differences = [[row[permutation[index]] - row[index]
                    for index in range(1, len(permutation))]
                   for permutation in galois_generators for row in raw]
    moved_order = image_order(differences, prime_value, power)
    fixed_order = exact_div(geometric_order, moved_order, 'fixed geometric order division')
    hecke_image_order = image_order(compose(stack, raw, modulus), prime_value, power)
    intersection_order = exact_div(geometric_order, hecke_image_order,
                                   'Hecke intersection order division')
    need(fixed_order % stable_order == 0,
         "fixed geometric group does not contain stable cusps")
    need(upper_order % intersection_order == 0,
         "upper group does not contain its cusp intersection")
    refined_index = (exact_div(fixed_order, stable_order, 'fixed/stable index division') *
                     exact_div(upper_order, intersection_order, 'upper/intersection index division'))
    reduction_exponent = min(valuation(value, prime_value) for value in reduction_orders)
    stable_exponent = valuation(stable_order, prime_value)
    need(reduction_exponent >= stable_exponent,
         "reduction bound excludes stable cusps")
    arithmetic_index = prime_value ** (reduction_exponent - stable_exponent)
    final_index = prime_value ** min(
        valuation(refined_index, prime_value),
        valuation(arithmetic_index, prime_value),
    )
    quotient_factors, outside_count, order_prime_count = order_prime_outside(
        upper, stable_matrix, raw, prime_value, power)
    need(fixed_order == stable_order,
         "this report requires fixed geometric factors")
    exact = final_index == 1 or outside_count == 0
    if exact:
        rational_factors = stable_factors
        rational_text = factors_string(rational_factors)
    else:
        rational_text = f"C; index divides {final_index}"
    print(
        "\t".join((
            label,
            str(level),
            ",".join(map(str, generators)),
            str(prime_value),
            str(curve.genus),
            factors_string(stable_factors),
            factors_string(stable_factors),
            factors_string(upper_factors),
            factors_string(quotient_factors),
            str(exact_div(fixed_order, stable_order, 'reported fixed/stable index division')),
            str(exact_div(upper_order, intersection_order, 'reported upper/intersection index division')),
            str(refined_index),
            str(arithmetic_index),
            str(final_index),
            str(outside_count),
            str(order_prime_count),
            rational_text,
            ",".join(map(str, tested_primes)),
        )),
        flush=True,
    )


def controls():
    try:
        check_probes(195, 2, [2, 7])
    except ValueError as error:
        need(str(error) == 'invalid reduction prime for primary torsion', 'unexpected equal-prime rejection')
        print('REJECT equal prime 2 for the 2-primary Hecke and point-count bounds')
    else:
        raise ValueError('accepted equal-characteristic bound')
    level, generators, prime_value = 80, (-1, 3, 13), 2
    curve = Surface(level, subgroup(level, generators))
    modulus, raw = primary_periods(curve, prime_value, 15)
    orbits, _ = curve.orbits(1)
    stable_matrix = orbit_matrix(raw, orbits)
    relation = CERT["operator"](curve, [(-1, 0, 0, 1, 1), (1, 0, 0, 1, -1)])
    relation[0][0] += 1
    try:
        need(not any(map(any, OPERATORS["action"](relation, stable_matrix, modulus))),
             "mutated Hecke relation accepted")
    except ValueError as error:
        need(str(error) == "mutated Hecke relation accepted",
             "unexpected negative-control failure")
        print("REJECT mutated Hecke relation: stable cusp is no longer killed")
    else:
        raise ValueError("accepted mutated Hecke relation")


def main():
    parser = ArgumentParser()
    parser.add_argument("--bound", type=int, default=101)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    if args.controls:
        controls()
        return
    need(args.bound == 101, "comparison replay requires bound 101")
    print("label\tN\tHgens\tell\tg\tC\tCfix\tU\tU/C\tfix/C\tU/(U∩G)\trefined\tarithmetic\tfinal\toutside-order-ell\tall-order-ell\tT\tprimes")
    for case in CASES:
        analyze(*case, bound=args.bound)


try:
    OPERATORS = runpy.run_path(str(HERE / "lib" / "operators.py"))
    CERT = OPERATORS["CERT"]
    FAREY = OPERATORS["FAREY"]
    Surface = OPERATORS["Surface"]
    adjoin = OPERATORS["SURF"]["adjoin"]
    image = OPERATORS["image"]
    need = OPERATORS["need"]
    orbit_matrix = OPERATORS["orbit_matrix"]
    prime = OPERATORS["prime"]
    smith_mod = OPERATORS["smith_mod"]
    transpose = OPERATORS["transpose"]
    upper_operator = OPERATORS["upper_operator"]
    determinant = OPERATORS["determinant"]
    if __name__ == '__main__':
        main()
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
