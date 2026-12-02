import argparse
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt, prod


def need(truth, message):
    if not truth:
        raise ValueError(message)


def powers(prime, base):
    result = {1: 0}
    value = base % prime
    while value not in result:
        result[value] = len(result)
        value = base * value % prime
    return result


def local(prime):
    need(prime % 3 == 1 and all(prime % divisor for divisor in range(2, isqrt(prime) + 1)), 'bad test prime')
    logarithm = next(logs for base in range(2, prime) if len(logs := powers(prime, base)) == prime - 1)
    length = 1
    while (prime - 1) % (3 * length) == 0:
        length *= 3
    return length, (prime - 1) // length, logarithm


def add_sparse(vector, source, scale, modulus):
    for index, value in source.items():
        residue = (vector.get(index, 0) + value * scale) % modulus
        if residue:
            vector[index] = residue
        else:
            vector.pop(index, None)


def smith_weights(vectors, order, modulus, reverse):
    valuations = [0] * modulus
    levels = Counter()
    nonzero = Counter()
    for value in range(1, modulus):
        reduced = value
        while reduced % 3 == 0:
            valuations[value] += 1
            reduced //= 3
    while vectors:
        stage = min((valuations[value] for vector in vectors for value in vector.values()), default=None)
        if stage is None:
            break
        candidates = ((index, vector) for index, vector in enumerate(vectors)
                      if any(valuations[value] == stage for value in vector.values()))
        position, pivot = min(candidates, key=lambda item: len(item[1]))
        vectors.pop(position)
        choices = [index for index, value in pivot.items() if valuations[value] == stage]
        column = max(choices) if reverse else min(choices)
        scale = 3 ** stage
        need(order % scale == 0, 'orbit lattice outside norm bound')
        levels[stage] += 1
        if sum(pivot.values()) // scale % 3:
            nonzero[stage] += 1
        inverse = pow(pivot[column] // scale, -1, modulus // scale)
        for vector in vectors:
            if column in vector:
                factor = -(vector[column] // scale) * inverse % (modulus // scale)
                add_sparse(vector, pivot, factor, modulus)
                need(column not in vector, 'pivot did not clear')
        vectors = [vector for vector in vectors if vector]
    return dict(sorted(levels.items())), bool(nonzero)


def evaluate(primes, generators, reverse=False, mutation=None):
    locals_data = [local(prime) for prime in primes]
    lengths = tuple(item[0] for item in locals_data)
    tails = tuple(2 * length for length in lengths)
    components = range(len(primes))
    identity = tuple(0 for component in components)
    logs = [tuple(locals_data[component][2][value] % lengths[component] for component, value in enumerate(row))
            for row in generators]
    sylow = {identity}
    for delta in logs:
        result = set(sylow)
        running = delta
        while running not in sylow:
            result.update(tuple((left + right) % length for left, right, length in zip(row, running, lengths))
                          for row in sylow)
            running = tuple((left + right) % length for left, right, length in zip(running, delta, lengths))
        sylow = result
    need(all(len({row[component] for row in sylow}) % 3 == 0 for component in components), 'zero local cubic image')
    need(not any(all(value != 0 and 3 * value % length == 0 for value, length in zip(row, lengths))
                 for row in sylow), 'elliptic roots present')
    order = len(sylow)
    modulus = 3 * order
    scalars = [tuple(locals_data[other][2][prime % primes[other]] % lengths[other]
                     if index != other else 0 for other in components) for index, prime in enumerate(primes)]

    def move(point, shifts, diagonal):
        moved = []
        for digit, length, shift in zip(point, lengths, shifts):
            if not digit:
                moved.append(0)
            else:
                orientation, offset = divmod(digit - 1, length)
                change = -shift if diagonal and orientation == 1 else shift
                moved.append(1 + orientation * length + (offset + change) % length)
        return tuple(moved)

    def replace(point, index, value):
        return point[:index] + (value,) + point[index + 1:]

    basis = {point: index for index, point in enumerate(product(*(range(tail) for tail in tails))) if point != identity}

    @lru_cache(None)
    def normal(point):
        if point == identity:
            return {}
        if point in basis:
            return {basis[point]: 1}
        missing = [slot for slot in components if point[slot] == tails[slot]]
        slot = missing[-1] if reverse else missing[0]
        without = replace(point, slot, 0)
        unit = pow(locals_data[slot][1], -1, modulus)
        result = {}
        add_sparse(result, normal(move(without, scalars[slot], False)), unit, modulus)
        add_sparse(result, normal(without), -unit, modulus)
        for digit in range(1, tails[slot]):
            coefficient = primes[slot] if digit <= lengths[slot] else 1
            add_sparse(result, normal(replace(point, slot, digit)), -coefficient, modulus)
        return result

    raw = set(product(*(range(1 + tail) for tail in tails))) - {identity}
    for point in raw | {identity}:
        need(sum(normal(point).values()) % 3 == int(point != identity), 'normal form lost the weight')
        for slot in components:
            if point[slot]:
                continue
            relation = {}
            for digit in range(1, tails[slot] + 1):
                coefficient = locals_data[slot][1] * (primes[slot] if digit <= lengths[slot] else 1)
                add_sparse(relation, normal(replace(point, slot, digit)), coefficient, modulus)
            add_sparse(relation, normal(point), 1, modulus)
            target = point if mutation == 'frobenius' else move(point, scalars[slot], False)
            add_sparse(relation, normal(target), -1, modulus)
            need(not relation, 'distribution relation failed')
    vectors = []
    group_order = sorted(sylow, reverse=reverse)
    for point in sorted(raw, reverse=reverse):
        if point not in raw:
            continue
        orbit = {move(point, member, True) for member in group_order}
        need(orbit <= raw and len(orbit) % 3 == 0, 'bad orbit partition')
        raw -= orbit
        vector = {}
        for other in sorted(orbit):
            add_sparse(vector, normal(other), 1, modulus)
        if vector:
            vectors.append(vector)
    need(not raw, 'missed raw symbol')
    levels, nonzero = smith_weights(vectors, order, modulus, reverse)
    rank = prod(tails) // order - 1
    need(sum(levels.values()) == rank + int(mutation == 'rank'), 'Burnside fixed rank disagrees')
    proper = sum(1 for row in sylow if all(row))
    return len(basis), rank, order, proper, levels, 3 if nonzero else 1


CASES = (
    ((7, 19), ((3, 3),)),
    ((73, 97), ((44, 44),)),
    ((7, 19, 37), ((2, 4, 1), (1, 1, 10))),
    ((7, 19, 109), ((2, 4, 3),)),
    ((7, 13, 31, 43), ((2, 1, 5, 6), (1, 3, 5, 36))),
    ((19, 151, 1483), ((4, 32, 38),)),
)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--reverse', action='store_true')
    parser.add_argument('--mutate', choices=('rank', 'frobenius'))
    options = parser.parse_args()
    planted = smith_weights([{0: 1, 1: 2}, {0: 3, 1: 3}], 3, 9, options.reverse)
    need(planted == ({0: 1, 1: 1}, True), 'positive image visible only after saturation was lost')
    print('Control: unsaturated weights zero, saturated weight image order 3.')
    expected = (({0: 10, 1: 1}, 1), ({0: 10, 1: 1}, 1),
                ({0: 68, 1: 3}, 1), ({0: 211, 1: 3, 2: 1}, 1),
                ({0: 128, 1: 15}, 1), ({0: 68, 1: 3}, 1))
    split_primes = CASES[-1][0]
    need(all(pow(other, local(prime)[1], prime) == 1 for other in split_primes for prime in split_primes
             if prime != other), 'scalar-trivial family hypothesis failed')
    for (primes, generators), answer in zip(CASES, expected, strict=True):
        size, rank, order, proper, levels, image = evaluate(primes, generators, options.reverse, options.mutate)
        need((levels, image) == answer, 'wrong Smith quotient or weight image')
        print(f'N={prod(primes)} primes={primes} signed CRT generators={generators}; '
              f'compressed rank={size}; |S|={order}; elements nonzero everywhere={proper}; '
              f'fixed rank={rank}; orbit Smith valuations={levels}; cubic weight image order={image}', flush=True)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        raise SystemExit(f'REFUSED: {error}') from error
