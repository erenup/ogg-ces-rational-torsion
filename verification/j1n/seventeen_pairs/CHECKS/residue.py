"""Complete residue-determinant norm test at the chosen horizontal point."""

from fractions import Fraction
from itertools import product
from math import inf


def rational_val(number, prime):
    number = Fraction(number)
    if not number:
        return inf
    num, den = number.numerator, number.denominator
    exponent = 0
    while num % prime == 0:
        num //= prime
        exponent += 1
    while den % prime == 0:
        den //= prime
        exponent -= 1
    return exponent


def val(element, prime):
    if prime == 2:
        return min(rational_val(element.real, 2), rational_val(element.omega, 2))
    if prime != 3:
        raise ValueError('expected 2 or 3')
    return min(2 * rational_val(element.real + element.omega, 3), 1 + 2 * rational_val(element.omega, 3))


def residual(number, modulus):
    number = Fraction(number)
    return number.numerator * pow(number.denominator, -1, modulus) % modulus


def unit_key(unit):
    if val(unit, 3) != 0:
        raise ValueError('not a wild unit')
    if residual(unit.real + unit.omega, 3) == 2:
        unit = -unit
    return residual(unit.real, 9), residual(unit.omega, 9)


def wild_determinants(uniformizer):
    ring = list(product(range(9), repeat=2))

    def mul(left, right):
        first, second = left
        third, fourth = right
        return (first * third - second * fourth) % 9, (first * fourth + second * third - second * fourth) % 9

    def add(left, right):
        return (left[0] + right[0]) % 9, (left[1] + right[1]) % 9

    def cube(item):
        return mul(item, mul(item, item))

    const = residual(uniformizer.real, 9), residual(uniformizer.omega, 9)
    square = mul(const, const)
    mixed = mul((-3, 0), const)
    second_terms = [(item, mul(const, cube(item))) for item in ring]
    third_terms = [(item, mul(square, cube(item))) for item in ring]
    answers = set()
    trials = 0
    for first in ring:
        if sum(first) % 3 == 0:
            continue
        leading = cube(first)
        for second, second_term in second_terms:
            subtotal = add(leading, second_term)
            factor = mul(mixed, mul(first, second))
            for third, third_term in third_terms:
                value = add(subtotal, add(third_term, mul(factor, third)))
                if sum(value) % 3 == 0:
                    raise ValueError('unit determinant not a unit')
                if sum(value) % 3 == 2:
                    value = tuple(-entry % 9 for entry in value)
                answers.add(value)
                trials += 1
    return trials, answers


def split_prime_data(element, prime, image):
    numerator = element.real.numerator * element.omega.denominator
    coeff = element.omega.numerator * element.real.denominator
    denominator = element.real.denominator * element.omega.denominator
    if numerator == coeff == 0:
        raise ValueError('zero at a split prime')
    modulus, lift = prime, image
    while (numerator + coeff * lift) % modulus == 0:
        digit = -((lift * lift + lift + 1) // modulus) * pow(2 * lift + 1, -1, prime) % prime
        lift += digit * modulus
        modulus *= prime
    num = numerator + coeff * lift
    top, bottom = rational_val(num, prime), rational_val(denominator, prime)
    return top - bottom, num // prime**top * pow(denominator // prime**bottom, -1, prime) % prime


def special(model):
    one, root, need = (model[key] for key in ('ONE', 'ROOT', 'need'))
    short, long = model['SHORT'], model['LONG']
    lam, value = one - root, root**2
    first, _ = model['fraction_values'](value)
    ratio = (first - model['ALPHA']) / (first - model['BETA'])
    factor = (value - long.conjugate()) / (value - long)
    fvalue = model['fvalue'](value)
    base = (value - long.conjugate()) / (value - short)
    need((ratio, factor, fvalue, base) == ((-19 - 99 * root) / 98, (9 + 10 * root) / 13,
         (-20 - 44 * root) / 3, one + 3 * root / 2), 'wrong specialization')
    need(val(ratio, 2) == -1, 'not cubic over K')
    rzero = -6 + 7 * root
    error = val(rzero**3 - ratio, 3)
    derivative = val(3 * rzero**2, 3)
    need((error, derivative) == (11, 2), 'Hensel data')
    relative = (val(rzero - one, 3), val(rzero - root, 3), val(factor * rzero - root**2, 3))
    need(relative == (1, 3, 2) and min(error - derivative - loss for loss in relative) >= 4
         and val(factor, 3) == 0, 'insufficient relative precision')
    extra = (value - short.conjugate()) * (rzero - one) * (rzero - root) * (factor * rzero - root**2) / lam**3
    need(val(extra, 3) == 3 and unit_key(extra / lam**3) == (0, 1), 'wrong G class')
    uniformizer = 4 + 5 * root
    need(val(uniformizer, 3) == 1 and val(fvalue, 3) == -2 and unit_key(fvalue * lam**3 / uniformizer) == (1, 0),
         'invalid Eisenstein replacement')
    trials, accepted = wild_determinants(uniformizer)
    need(trials == 54 * 81**2 and accepted == {(0, 7), (1, 0), (1, 3), (1, 6), (2, 5),
         (3, 1), (5, 5), (6, 4), (8, 5)}, 'incomplete determinant image')

    def residue_test(tested):
        key = unit_key(tested / uniformizer**val(tested, 3))
        return key, key in accepted

    need(residue_test(fvalue)[1] and residue_test(fvalue**-2)[1], 'known wild norm rejected')
    need(residue_test(base)[1] and not residue_test(extra)[1], 'wild positive/negative controls')
    print('wild controls: f=N(h) and f^-2 pass; G fails; all', trials, 'unit determinants enumerated')
    print('normalized norm units mod 9:', sorted(accepted))
    print('x=z^2: D, v/r, f, B =', *(str(item) for item in (ratio, factor, fvalue, base)))
    print('at lambda: Hensel error, derivative, three losses, v(G), unit(G):', error, derivative,
          relative, val(extra, 3), unit_key(extra / lam**3))
    data = (fvalue, base, ratio)
    print('absolute field norms of f,B,D:', *[(item * item.conjugate()).real for item in data])
    for item in data:
        size = (item * item.conjugate()).real
        for start in (size.numerator, size.denominator):
            rest = start
            for prime in (2, 3, 7, 13):
                while rest % prime == 0:
                    rest //= prime
            need(rest == 1, 'unexpected support')
        for coeff in (item.real, item.omega):
            rest = coeff.denominator
            for prime in (2, 3, 7, 13):
                while rest % prime == 0:
                    rest //= prime
            need(rest == 1, 'unexpected denominator support')
    need(tuple(val(item, 2) for item in data) == (2, -1, -1), 'inert place over 2')
    print('over 2: (2,-1,-1); D totally ramified, restriction passes')
    for prime, image, expected in [(7, 2, ((0, 6), (0, 4), (0, 5))), (7, 4, ((1, 1), (1, 4), (-2, 6))),
                                   (13, 3, ((0, 10), (0, 12), (0, 5))), (13, 9, ((1, 5), (0, 8), (2, 8)))]:
        pair = tuple(split_prime_data(item, prime, image) for item in data)
        need(pair == expected, 'split-place residues')
        (order, alpha), (valuation, beta), (cubic_order, _) = pair
        symbol = pow(pow(beta, order, prime) * pow(alpha, -valuation, prime), (prime - 1) // 3, prime)
        need(cubic_order % 3 or symbol == 1, 'unresolved norm at split place')
        print('over', prime, 'z ->', image, '(ord,lc) of f,B,D:', pair, 'tame symbol', symbol,
              'pass after restriction')
    return lambda left, right: residue_test((base * extra)**left * base**right)
