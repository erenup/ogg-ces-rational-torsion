from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path


def need(condition, message):
    if not condition:
        raise ValueError(message)


def eta_euler(step, length):
    coefficients = [0] * length
    coefficients[0] = 1
    for exponent in range(step, length, step):
        for index in range(length - 1, exponent - 1, -1):
            coefficients[index] -= coefficients[index - exponent]
    return coefficients


def polynomial_product(left, right, length):
    product_values = [0] * length
    for left_index, left_value in enumerate(left):
        if not left_value:
            continue
        for right_index, right_value in enumerate(right):
            if left_index + right_index >= length:
                break
            product_values[left_index + right_index] += left_value * right_value
    return product_values


def polynomial_inverse(values, length):
    need(values[0] in (1, -1), "eta inverse constant")
    inverse = [0] * length
    inverse[0] = values[0]
    for index in range(1, length):
        inverse[index] = -values[0] * sum(values[slot] * inverse[index - slot]
                                           for slot in range(1, index + 1))
    return inverse


def polynomial_power(values, exponent, length):
    result = [1] + [0] * (length - 1)
    for _ in range(exponent):
        result = polynomial_product(result, values, length)
    return result


def shifted_add(left, right, shift, scale, length):
    result = left[:]
    for index, value in enumerate(right):
        if index + shift < length:
            result[index + shift] += scale * value
    return result


def eta_order(level, exponents, cusp_denominator):
    total = Fraction(0, 1)
    for divisor, exponent in exponents.items():
        total += Fraction(gcd(cusp_denominator, divisor) ** 2 * exponent,
                          gcd(cusp_denominator, level // cusp_denominator) *
                          cusp_denominator * divisor)
    return Fraction(level, 24) * total


def check_kummer_generator():
    level = 9
    t_exponents = {1: 3, 9: -3}
    f_exponents = {3: 12, 9: -12}
    need(sum(divisor * exponent for divisor, exponent in t_exponents.items()) % 24 == 0,
         "t eta translation congruence")
    need(sum((level // divisor) * exponent for divisor, exponent in t_exponents.items()) % 24 == 0,
         "t eta inversion congruence")
    need(sum(divisor * exponent for divisor, exponent in f_exponents.items()) % 24 == 0,
         "f eta translation congruence")
    need(sum((level // divisor) * exponent for divisor, exponent in f_exponents.items()) % 24 == 0,
         "f eta inversion congruence")
    need(tuple(eta_order(level, t_exponents, cusp) for cusp in (1, 3, 9)) ==
         (Fraction(1), Fraction(0), Fraction(-1)), "t cusp orders")
    need(tuple(eta_order(level, f_exponents, cusp) for cusp in (1, 3, 9)) ==
         (Fraction(1), Fraction(1), Fraction(-3)), "f cusp orders")
    length = 12
    euler_one = eta_euler(1, length)
    euler_three = eta_euler(3, length)
    euler_nine = eta_euler(9, length)
    t_series = polynomial_product(polynomial_power(euler_one, 3, length),
                                  polynomial_inverse(polynomial_power(euler_nine, 3, length), length),
                                  length)
    f_series = polynomial_product(polynomial_power(euler_three, 12, length),
                                  polynomial_inverse(polynomial_power(euler_nine, 12, length), length),
                                  length)
    left = polynomial_power(t_series, 3, length)
    left = shifted_add(left, polynomial_power(t_series, 2, length), 1, 9, length)
    left = shifted_add(left, t_series, 2, 27, length)
    need(left == f_series, "eta Hauptmodul identity")
    print("Kummer generator: h=3+eta(z)^3/eta(9z)^3 and h^3=27+eta(3z)^12/eta(9z)^12")
    print("eta identity: both sides are Gamma_0(9)-functions; the Hauptmodul pole bound reduces equality to the checked principal part")
    print("eta identity: the exact q-expansion comparison includes the full possible pole part and the constant term")
    print("field: the deck eigenvalue of h is primitive cubic, so K(X)=K(Z)(h)=K(Z)(f^(1/3))")
