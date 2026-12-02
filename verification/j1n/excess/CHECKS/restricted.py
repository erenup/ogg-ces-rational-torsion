"""Binary geometric-cusp separators on restricted loops, using translation fibres."""

from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
LABELS = run_path(str(HERE / 'local_labels.py'))
ELIM = run_path(str(HERE / 'loops/windings.py'))
ROWS = {80: ((3, 13), [2]), 260: ((7, 9), [2]), 520: ((9, 37), [2]),
        1105: ((4, 7, 9), [2, 2]), 3485: ((2, 3), [4])}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def subgroup(level, generators):
    seen, queue = {1}, [1]
    for source in queue:
        for generator in (*generators, -1):
            dest = source * generator % level
            if dest not in seen:
                require(gcd(dest, level) == 1, 'nonunit generator')
                queue.append(dest)
                seen.add(dest)
    return tuple(sorted(seen))


def cells(level, group, primitive):
    used, result = set(), []
    for first in range(level):
        divisor = gcd(first, level)
        for second in range(divisor):
            seed = (first, second)
            if seed in used or (gcd(second, divisor) != 1 if primitive else not any(seed)):
                continue
            orbit = {(first * unit % level, second * pow(unit, -1, level) % divisor) for unit in group}
            require(not orbit.intersection(used), 'overlapping triangular orbits')
            used.update(orbit)
            result.append(tuple(sorted(orbit)))
    return result


def cusps(level, group):
    divisors = [value for value in range(1, level + 1) if level % value == 0]
    result = []
    for orbit in cells(level, group, True):
        lower, top = orbit[0]
        lower = lower or level
        while gcd(top, lower) != 1:
            top += gcd(level, lower)
        width = next(width for width in divisors if lower**2 * width % level == 0 and
                     (1 - top * lower * width) % level in group)
        matrix = (1 - top*lower*width, top**2*width, -lower**2*width, 1 + top*lower*width)
        result.append((top, lower, width, matrix))
    index = level**2 // prod(prime**2 for prime, _ in LABELS['factor'](level)) * prod(
        prime**2 - 1 for prime, _ in LABELS['factor'](level)) // len(group)
    require(sum(cusp[2] for cusp in result) == index, 'incorrect cusp coverage')
    return result


def geometric_basis(level, group, places):
    bernoulli = [level**2 + 6 * value * (value-level) for value in range(level)]
    selected, pivots = [], {}
    for orbit in sorted(cells(level, group, False), key=lambda orbit: (len(orbit), orbit[0])):
        stretch = level // gcd(orbit[0][0], level)
        pairs = tuple((first, second * stretch % level) for first, second in orbit)
        orders = []
        for top, lower, width, _ in places:
            common = gcd(stretch, lower)
            numerator, denominator = stretch * top // common, lower // common
            scale = width * common**2
            require(scale % stretch == 0, 'nonintegral cusp width conversion')
            orders.append(scale // stretch * sum(bernoulli[(left*numerator + right*denominator) % level]
                                                  for left, right in pairs))
        require(not sum(orders), 'orbit product divisor degree')
        vector = [entry % 65537 for entry in orders]
        for pivot, previous in pivots.items():
            if vector[pivot]:
                vector = [(entry-vector[pivot]*other) % 65537 for entry, other in zip(vector, previous)]
        pivot = next((idx for idx, value in enumerate(vector) if value), None)
        if pivot is not None:
            inverse = pow(vector[pivot], -1, 65537)
            pivots[pivot] = [value*inverse % 65537 for value in vector]
            selected.append((stretch, pairs, orders))
            if len(selected) == len(places) - 1:
                break
    require(len(selected) == len(places)-1, 'incomplete rational unit span')
    return selected


@lru_cache(maxsize=None)
def word(matrix):
    top, side, lower, bottom = matrix
    require(top*bottom - lower*side == 1, 'nonunimodular loop')
    factors = []
    while lower:
        digit = (2*top + lower) // (2*lower)
        if digit:
            factors.append(digit)
        factors.append(None)
        top, side, lower, bottom = lower, bottom, digit*lower - top, digit*bottom - side
    if top == -1:
        factors.extend((None, None))
    if side:
        factors.append(side * top)
    return tuple(factors)


def period(level, basis_element, matrix, saw, bernoulli):
    stretch, pairs, _ = basis_element
    top, side, lower, bottom = matrix
    require(lower % stretch == 0, 'wrong compressed level')
    operations = word((top, stretch*side, lower//stretch, bottom))
    total = 0
    for left, right in pairs:
        for digit in operations:
            if digit is None:
                total -= 3 * saw[left] * saw[right]
                left, right = right, (-left) % level
            else:
                total += digit * bernoulli[left]
                right = (right + digit*left) % level
    return total


def test(level, mutation):
    generators, expected = ROWS[level]
    group = subgroup(level, generators)
    chars, roots2, roots3, _, cosets, labels, _, primary, _, _ = LABELS['local'](level, group)
    require(primary == expected and not roots2 and not roots3, 'rational input, or unexpected elliptic point')
    places = cusps(level, group)
    geometric = geometric_basis(level, group, places)
    bernoulli = [level**2 + 6 * value * (value-level) for value in range(level)]
    saw = [0] + [2*value-level for value in range(1, level)]
    if mutation == 'edge':
        bernoulli[0] += 1
    for element in geometric:
        for idx in {0, len(places)//2, len(places)-1}:
            require(period(level, element, places[idx][3], saw, bernoulli) == element[2][idx],
                    'parabolic logarithm disagrees with geometric cusp order')
    extra = []
    for multiplier in (1, 2, 3, 4, 5, 7):
        lower = multiplier * level
        for top in group:
            if gcd(top, lower) != 1:
                continue
            bottom = pow(top, -1, lower)
            extra.append((top, (top*bottom-1)//lower, lower, bottom))
    loops = [place[3] for place in places]
    columns = [element[2].copy() for element in geometric]
    def target(point):
        weight, sign = point
        return [(3*weight*sum(-3 if digit is None else digit for digit in word(matrix)) +
                 2*chars.at(sign, matrix[0] % level)) % 4 for matrix in loops]
    pending = [label for label in labels if any(label)]
    failures = {}
    for start in range(0, len(extra), 16):
        batch = extra[start:start+16]
        loops.extend(batch)
        for element, column in zip(geometric, columns):
            column.extend(period(level, element, matrix, saw, bernoulli) for matrix in batch)
        saturated = ELIM['saturated_basis'](columns, 2)
        for label in pending.copy():
            tested = (0, 0) if mutation == 'zero' else label
            vector = target(tested)
            fail = ELIM['member_digits'](vector, saturated, 2, 2)
            if fail:
                cert = ELIM['separator'](vector, saturated, columns, 2, fail)
                failures[label] = cert
                pending.remove(label)
        if not pending or (mutation == 'zero' and start >= 32):
            break
    require(not pending, 'nonzero label has no geometric separator on the selected loops')
    relations = [point for point, label in cosets.items() if label == (0, 0)]
    require(any(any(target(point)) for point in relations), 'vacuous positive controls')
    require(all(ELIM['member_digits'](target(point), saturated, 2, 2) is None for point in relations),
            'rational relation excluded by the geometric test')
    doubled = {cosets[LABELS['plus'](label, label)] for label in labels} - {(0, 0)}
    require(doubled <= failures.keys() and len(doubled) == expected.count(4), 'quartic double omitted')
    print(f'N={level} gens={generators} |H|={len(group)} E2={primary} cusps={len(places)} '
          f'rank={len(geometric)} loops={len(loops)} positive_relations={len(relations)}')
    print('  loops-sha256', sha256(repr(loops).encode()).hexdigest())
    for label in labels:
        if any(label):
            print(f'  label (w={label[0]},chi({tuple(generators)})={chars.word(label[1], generators)}) '
                  f'double={label in doubled}: '+failures[label])
    print('  I2=0')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--level', type=int, choices=tuple(ROWS))
    parser.add_argument('--mutate', choices=('edge', 'zero'))
    options = parser.parse_args()
    try:
        for level in ([options.level] if options.level else ROWS):
            test(level, options.mutate)
    except (ValueError, OSError) as error:
        raise SystemExit('REFUSED: '+str(error)) from error


if __name__ == '__main__':
    main()
