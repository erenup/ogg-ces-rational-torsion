"""The excluded prime at (14,7): coordinates, cusp action and split counts."""

from math import gcd, isqrt
from sys import argv


def need(condition, message):
    if not condition:
        raise ValueError(message)


def residue(terms):
    coefficients = [0] * 7
    for exponent, value in terms:
        coefficients[exponent % 7] += value
    return tuple(value - coefficients[-1] for value in coefficients[:-1])


def constant(value):
    return residue(((0, value),))


def product(left, right):
    return residue((first + second, entry * other) for first, entry in enumerate(left)
                   for second, other in enumerate(right))


def combine(*terms):
    return tuple(sum(factor * vector[index] for factor, vector in terms) for index in range(6))


def conjugate(vector):
    return residue((-exponent, value) for exponent, value in enumerate(vector))


def point(mutation):
    delta = residue(((0, 1), (1, 2), (2, 2), (4, 2)))
    need(product(delta, delta) == constant(-7) and conjugate(delta) == combine((-1, delta)),
         'period does not give the imaginary square root of -7')
    abscissa = combine((1, constant(4 if mutation == 'wrong-point' else 3)), (1, delta))
    ordinate = combine((-1, constant(11)), (-1, delta))
    left = combine((2, product(ordinate, ordinate)), (4, product(abscissa, ordinate)), (32, ordinate))
    right = combine((1, product(product(abscissa, abscissa), abscissa)), (-64, abscissa))
    need(left == right, 'candidate is not on the Weierstrass curve')
    need(combine((1, abscissa), (1, ordinate)) == constant(-8), 'candidate is not its own inverse')
    need(conjugate(abscissa) != abscissa, 'candidate has real abscissa')
    print('Phi_7 basis 1,z,...,z^5: delta =', delta, '; delta^2=-7, conjugate=-delta')
    print('8*x =', abscissa, '; 16*y =', ordinate, '; nonreal affine point of order 2')


def representative(top, bottom):
    return min((sign * (top + shift * bottom) % 14, sign * bottom % 14)
               for sign in (-1, 1) for shift in range(14))


def cusps(mutation):
    labels = {representative(top, bottom) for top in range(14) for bottom in range(14)
              if gcd(top, bottom, 14) == 1}
    kernel = [unit for unit in range(14) if gcd(unit, 14) == 1 and unit % 7 == 1]
    need(kernel == [1], 'some geometric cusps may not be individually defined over K')
    multiplier = 3 if mutation == 'wrong-action' else -1
    fixed = sum(representative(top, multiplier * bottom) == (top, bottom) for top, bottom in labels)
    print('primitive-column orbits =', len(labels), '; coefficient kernel =', kernel, '; conjugation fixes', fixed)
    need(fixed == len(labels), 'coefficient action does not fix every geometric cusp')
    need(len(labels) == 12, 'wrong number of geometric cusps')
    return len(labels)


def reduction_count(prime, mutation):
    need(all(prime % divisor for divisor in range(2, isqrt(prime) + 1)) and prime % 7 == 1
         and -28 % prime != 0, 'not a good split prime')
    affine = [(abscissa, ordinate) for abscissa in range(prime) for ordinate in range(prime)
              if (ordinate**2 + abscissa * ordinate + ordinate - abscissa**3 + abscissa) % prime == 0]
    need(all((2 * ordinate + abscissa + 1) % prime or (ordinate - 3 * abscissa**2 + 1) % prime
             for abscissa, ordinate in affine), 'singular affine reduction')
    order = len(affine) + int(mutation != 'omit-infinity')
    print('prime', prime, ': affine', len(affine), '; projective count', order)
    return order


def verify(mutation):
    point(mutation)
    lower = cusps(mutation)
    primes = (29, 43)
    counts = [reduction_count(prime, mutation) for prime in primes]
    need(counts[0] % primes[1] and counts[1] % primes[0], 'other reduction does not exclude the omitted characteristic')
    upper = gcd(*counts)
    candidates = [order for order in range(lower, upper // 2 + 1) if upper % (2 * order) == 0]
    need(len(candidates) == 1, 'split counts and the disjoint involution do not force a unique cusp order')
    cusp_order, = candidates
    need(2 * cusp_order == upper, 'lower bound does not exhaust the torsion upper bound')
    print('possible cusp orders =', candidates, '; full torsion order =', upper, '; quotient order =', upper // cusp_order)


if __name__ == '__main__':
    try:
        need(argv[1:] in ([], ['wrong-point'], ['wrong-action'], ['omit-infinity']), 'unknown example mutation')
        verify(argv[1] if len(argv) == 2 else '')
    except ValueError as error:
        print('REFUSED:', error)
        raise SystemExit(2)
