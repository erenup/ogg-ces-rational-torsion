"""An explicit cyclic cocycle and its index-two restriction, using only Yang's column law."""

from math import gcd


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def column(level, weights):
    need(all(1 <= label <= level // 2 for label in weights), 'invalid folded label')
    return tuple(weights.get(label, 0) for label in range(1, level // 2 + 1))


def combine(first, second, multiplier=1):
    need(len(first) == len(second), 'incompatible columns')
    return tuple(left + multiplier * right for left, right in zip(first, second))


def moment(vector, power):
    return sum(weight * label**power for label, weight in enumerate(vector, 1))


def admissible(level, vector):
    return moment(vector, 0) % 12 == 0 and moment(vector, 2) % (level * gcd(level, 2)) == 0


def fold(level, label):
    return min(label % level, (-label) % level)


def permute(level, diagonal, vector):
    need(gcd(level, diagonal) == 1, 'nonunit diagonal')
    result = [0] * len(vector)
    for label, weight in enumerate(vector, 1):
        result[fold(level, diagonal * label) - 1] += weight
    return tuple(result)


def transform(level, diagonal, unit):
    scalar, vector = unit
    need(admissible(level, vector), 'inadmissible transformed product')
    bottom = pow(diagonal, -1, level)
    side = (diagonal * bottom - 1) // level
    numerator = level * (diagonal + bottom - 3) * moment(vector, 0)
    for label, weight in enumerate(vector, 1):
        numerator += 6 * weight * (diagonal * side * label**2 - level * side * label
                                   + level * (diagonal * label // level))
    turn, remainder = divmod(numerator, 6 * level)
    need(remainder == 0, 'nonrational Yang phase')
    return scalar * (-1 if turn % 2 else 1), permute(level, diagonal, vector)


def product(first, second):
    return first[0] * second[0], combine(first[1], second[1])


def boundary(level, diagonal, vector):
    scalar, shifted = transform(level, diagonal, (1, vector))
    return scalar, combine(vector, shifted, -1)


def cyclic_norm(level, diagonal, unit, order):
    identity = (1, column(level, {}))
    value, current = identity, unit
    for _ in range(order):
        value = product(value, current)
        current = transform(level, diagonal, current)
    need(current == unit, 'diamond power not identity')
    return value


def reject(operation, message):
    try:
        operation()
    except ValueError as error:
        need(str(error) == message, 'unexpected mutation diagnostic')
        return
    raise ValueError('mutation accepted: ' + message)


def main():
    level, diagonal = 85, 2
    identity = (1, column(level, {}))
    powers = {pow(diagonal, index, level) for index in range(8)}
    signed = powers | {-unit % level for unit in powers}
    need(len(signed) == 16 and pow(diagonal, 8, level) == 1, 'effective order')
    need(all((unit**2 + 1) % level and (unit**2 + unit + 1) % level for unit in signed), 'open inertia')
    potential = column(level, {1: 3, 2: -3, 3: 1})
    need((moment(potential, 0), moment(potential, 2)) == (1, 0), 'potential moments')
    generator = (1, combine(potential, permute(level, diagonal, potential), -1))
    need(admissible(level, generator[1]) and cyclic_norm(level, diagonal, generator, 8) == identity,
         'cyclic norm')
    orbits = {tuple(sorted({fold(level, unit * label) for unit in powers})) for label in range(1, 43)}
    sizes = sorted(map(len, orbits))
    need(sizes == [2, 4, 4, 8, 8, 8, 8] and sum(sizes) == len(potential), 'even orbit obstruction')

    square_fixed = column(level, {5: 1, 10: 1, 20: 1, 40: 1, 17: -1, 34: -1})
    square_unit = combine(combine(potential, potential), square_fixed, -1)
    need(permute(level, 2, square_fixed) == square_fixed and admissible(level, square_unit), 'square lift')
    need(boundary(level, 2, square_unit) == product(generator, generator), 'square coboundary')

    restricted = product(generator, transform(level, 2, generator))
    subgroup_fixed = column(level, {1: 1, 4: 1, 16: 1, 21: 1, 5: -1, 20: -1, 17: -1})

    def restriction(correction):
        actual_unit = combine(potential, correction, -1)
        need(permute(level, 4, correction) == correction and admissible(level, actual_unit), 'restriction lift')
        scalar, vector = boundary(level, 4, actual_unit)
        need(vector == restricted[1], 'restriction exponents')
        need(scalar == restricted[0], 'restriction scalar')

    restriction(subgroup_fixed)
    reject(lambda: restriction(column(level, {17: 3, 34: -2})), 'restriction scalar')
    reject(lambda: need(cyclic_norm(level, 2, (2, generator[1]), 8) == identity, 'nontrivial norm'),
           'nontrivial norm')

    compact = column(5, {1: 60})
    need(admissible(5, compact) and any(boundary(5, 2, compact)[1]), 'compact counterexample')
    period = column(7, {1: -14, 2: 21, 3: -7})
    coboundary = boundary(7, 2, period)
    trivial7 = (1, column(7, {}))
    need(coboundary[0] == -1 and cyclic_norm(7, 2, coboundary, 3) == trivial7, 'signed moment period')
    need(cyclic_norm(7, 2, (1, coboundary[1]), 3) == (-1, trivial7[1]), 'raw unsigned period')
    half = column(8, {1: 4, 2: -5, 4: 1})
    need(admissible(8, half) and (moment(half, 0), moment(half, 1), moment(half, 2)) == (0, -2, 0),
         'ordinary even half-column')
    print('N=85, <2>: effective order 8; no open branch; actual cyclic norm +1.')
    print('Folded orbit lengths 2,4,4,8,8,8,8: odd total weight cannot be a coboundary.')
    print('Explicit rational units certify order 2 and trivial restriction to <4> (index 2).')
    print('Controls rejected: correct restricted exponents with opposite scalar; scalar 2 in cyclic norm.')
    print('N=5 compact divisor need not be invariant; N=8 admits an odd exponent on the ordinary half-column.')
    print('N=7, g=2: the raw 7Y period has sign -1; suppressing it makes the order-three norm -1.')


if __name__ == '__main__':
    main()
