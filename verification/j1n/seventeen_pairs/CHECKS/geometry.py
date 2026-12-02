"""Exact primitive rows and cusp representatives."""
import math

def fail(message):
    raise ValueError(message)


def extended_gcd(first, second):
    old_r, r = abs(first), abs(second)
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        quotient = old_r // r
        old_r, r = r, old_r - quotient * r
        old_s, s = s, old_s - quotient * s
        old_t, t = t, old_t - quotient * t
    first_sign = 1 if first >= 0 else -1
    second_sign = 1 if second >= 0 else -1
    return old_r, old_s * first_sign, old_t * second_sign


def is_prime(value):
    if value < 2:
        return False
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            return value == divisor
        divisor = 3 if divisor == 2 else divisor + 2
    return True


def canonical_cusp(first, second, level):
    divisor = math.gcd(second, level) if second else level
    positive = (first % divisor, second % level)
    negative = ((-first) % divisor, (-second) % level)
    return min(positive, negative)


def representative_with_bottom_row(pair, level):
    bottom_left, bottom_right = pair
    if bottom_left == 0:
        bottom_left = level
    else:
        shift = 0
        while math.gcd(bottom_left, bottom_right + level * shift) != 1:
            shift += 1
            if shift > 100000:
                fail("bottom-row lift exceeded its deterministic search bound")
        bottom_right += level * shift
    divisor, coefficient_left, coefficient_right = extended_gcd(
        bottom_left, bottom_right
    )
    if divisor != 1:
        fail("the bottom row did not lift to a primitive row")
    top_left = coefficient_right
    top_right = -coefficient_left
    if top_left * bottom_right - top_right * bottom_left != 1:
        fail("the bottom-row lift has determinant different from one")
    return [[top_left, top_right], [bottom_left, bottom_right]]


