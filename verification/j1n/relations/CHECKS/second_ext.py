"""Compute the proper extension from signed labels and canonical cusp divisors."""

import argparse
import json
import runpy
from collections import deque
from itertools import product
from fractions import Fraction
from math import gcd, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent
ZERO = (0, 0, 0)
POTENTIAL = ((1, 3), (2, -3), (3, 1))


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def exact(value, divisor, reason):
    quotient, remainder = divmod(value, divisor)
    need(not remainder, reason)
    return quotient


def dot(left, right):
    return sum(first * second for first, second in zip(left, right, strict=True))


def difference(left, multiplier, right):
    return [first - multiplier * second for first, second in zip(left, right, strict=True)]


def true_word(level, generators, weight, mask):
    steps = [(-1, weight % 2), *((unit, (mask >> pos) & 1) for pos, unit in enumerate(generators))]
    bits, queue = {1: 0}, deque([1])
    while queue:
        current = queue.popleft()
        for unit, bit in steps:
            dest, value = current * unit % level, bits[current] ^ bit
            if dest not in bits:
                bits[dest] = value
                queue.append(dest)
            elif bits[dest] != value:
                return None
    return bits


def affine_kernel(constraints, targets):
    size = len(constraints[0][1])
    basis = [[int(row == col) for col in range(size)] for row in range(size)]
    solutions = [[0] * size for _ in targets]
    index = 1
    for step, (modulus, weights) in enumerate(constraints):
        values = [dot(row, weights) % modulus for row in basis]
        for pos in range(1, size):
            while values[pos]:
                quotient = values[0] // values[pos]
                basis[0], basis[pos] = basis[pos], difference(basis[0], quotient, basis[pos])
                values[0], values[pos] = values[pos], values[0] % values[pos]
        common = gcd(modulus, values[0])
        period = modulus // common
        for pos, target in enumerate(targets):
            residual = exact(target[step] - dot(solutions[pos], weights), common, 'inconsistent orbit target')
            multiple = residual * pow(values[0] // common, -1, period) % period
            solutions[pos] = difference(solutions[pos], -multiple, basis[0])
        basis[0] = [period * entry for entry in basis[0]]
        index *= period
    need(all(dot(row, weights) % modulus == 0 for row in basis for modulus, weights in constraints),
         'unit lattice congruences')
    need(all((dot(row, weights) - target[step]) % modulus == 0 for row, target in zip(solutions, targets)
             for step, (modulus, weights) in enumerate(constraints)), 'affine orbit congruences')
    need(abs(BASE['determinant'](basis)) == index, 'kernel index by Bareiss')
    return basis, solutions, index


def bezout(first, second):
    older, newer = (first, 1, 0), (second, 0, 1)
    while newer[0]:
        older, newer = newer, difference(older, older[0] // newer[0], newer)
    return older


def smith(matrix, order, vectors=()):
    """Smith over Z/order; certificate determinant supplied by the caller; map attached row vectors."""
    size = len(matrix)
    need(order > 0 and all(len(row) == size for row in [*matrix, *vectors]), 'invalid Smith input')
    rows = [[entry % order for entry in row] for row in [*matrix, *vectors]]
    factors = []
    for pivot in range(size):
        choices = ((gcd(entry, order), pos, col) for pos in range(pivot, size)
                   for col, entry in enumerate(rows[pos][pivot:], pivot) if entry)
        best = None
        for choice in choices:
            if best is None or choice < best:
                best = choice
            if choice[0] == 1:
                break
        if best is None:
            factors.extend([order] * (size - pivot))
            break
        _, pos, col = best
        rows[pivot], rows[pos] = rows[pos], rows[pivot]
        for row in rows:
            row[pivot], row[col] = row[col], row[pivot]
        while True:
            value = rows[pivot][pivot]
            divisor = gcd(value, order)
            period = order // divisor
            unit = pow(value // divisor, -1, period)
            while gcd(unit, order) != 1:
                unit += period
            rows[pivot] = [entry * unit % order for entry in rows[pivot]]
            need(rows[pivot][pivot] == divisor, 'normalized Smith pivot')
            restarted = False
            for pos in range(pivot + 1, size):
                entry = rows[pos][pivot]
                if not entry:
                    continue
                if entry % divisor == 0:
                    rows[pos] = [val % order for val in difference(rows[pos], entry // divisor, rows[pivot])]
                else:
                    common, first, second = bezout(divisor, entry)
                    left, right = rows[pivot], rows[pos]
                    rows[pivot] = [(first * old + second * new) % order for old, new in zip(left, right)]
                    rows[pos] = [((divisor // common) * new - (entry // common) * old) % order
                                 for old, new in zip(left, right)]
                    restarted = True
                    break
            if restarted:
                continue
            for col in range(pivot + 1, size):
                entry = rows[pivot][col]
                if not entry:
                    continue
                if entry % divisor == 0:
                    scale = entry // divisor
                    for row in rows:
                        row[col] = (row[col] - scale * row[pivot]) % order
                else:
                    common, first, second = bezout(divisor, entry)
                    for row in rows:
                        old, new = row[pivot], row[col]
                        row[pivot] = (first * old + second * new) % order
                        row[col] = ((divisor // common) * new - (entry // common) * old) % order
                    restarted = True
                    break
            if restarted:
                continue
            bad = next((pos for pos in range(pivot + 1, size)
                        if any(entry % divisor for entry in rows[pos][pivot + 1:])), None)
            if bad is None:
                factors.append(divisor)
                break
            rows[pivot] = [(first + second) % order for first, second in zip(rows[pivot], rows[bad])]
    need(len(factors) == size and prod(factors) == order and
         all(larger % smaller == 0 for smaller, larger in zip(factors, factors[1:])), 'Smith determinant or chain')
    need(all(entry == (factors[pos] % order if col == pos else 0) for pos in range(size)
             for col, entry in enumerate(rows[pos])), 'Smith nondiagonal residue')
    return factors, [[entry % factor for entry, factor in zip(row, factors)] for row in rows[size:]]


def unit_residues(modulus):
    return [value for value in range(modulus) if gcd(value, modulus) == 1] if modulus > 1 else [0]


def cusp_canonical(d, first, quotient, second):
    first %= d if d > 1 else 1
    second %= quotient if quotient > 1 else 1
    positive = (first, second)
    negative = ((-first) % d if d > 1 else 0,
                (-second) % quotient if quotient > 1 else 0)
    chosen = min(positive, negative)
    return d, chosen[0], chosen[1]


def cusp_classes(level):
    classes = []
    for divisor in range(1, level + 1):
        if level % divisor:
            continue
        quotient = level // divisor
        for first in unit_residues(divisor):
            for second in unit_residues(quotient):
                cusp = cusp_canonical(divisor, first, quotient, second)
                if cusp not in classes:
                    classes.append(cusp)
    return tuple(classes)


def cusp_diamond(cusp, unit, level):
    divisor, first, second = cusp
    quotient = level // divisor
    inverse = pow(unit, -1, divisor) if divisor > 1 else 0
    return cusp_canonical(divisor, first * inverse if divisor > 1 else 0,
                          quotient, unit * second if quotient > 1 else 0)


def cusp_galois(cusp, unit, level):
    divisor, first, second = cusp
    quotient = level // divisor
    inverse = pow(unit, -1, quotient) if quotient > 1 else 0
    return cusp_canonical(divisor, first, quotient,
                          inverse * second if quotient > 1 else 0)


def cusp_model(model, orbits):
    level = model.level
    classes = cusp_classes(level)
    indices = {cusp: position for position, cusp in enumerate(classes)}
    geometric = []
    unseen = set(indices.values())
    while unseen:
        first = min(unseen)
        orbit = frozenset(indices[cusp_diamond(classes[first], unit, level)]
                           for unit in model.group)
        unseen -= orbit
        geometric.append(orbit)
    geometric_indices = {orbit: position for position, orbit in enumerate(geometric)}
    stable = []
    unseen = set(range(len(geometric)))
    full_units = [unit for unit in range(level) if gcd(unit, level) == 1]
    while unseen:
        first = min(unseen)
        orbit = frozenset(geometric_indices[frozenset(
            indices[cusp_galois(classes[position], unit, level)]
            for position in geometric[first])]
            for unit in full_units)
        unseen -= orbit
        stable.append(orbit)
    rows = []
    for stable_orbit in stable:
        point = min(stable_orbit)
        upstairs_orbit = geometric[point]
        cusp = classes[min(upstairs_orbit)]
        divisor, first, second = cusp
        ramification = exact(len(model.group), len(upstairs_orbit), 'cusp ramification')
        degree = len(stable_orbit)
        quotient = level // divisor
        width = exact(quotient, ramification, 'cusp width ramification')
        lift_first = next(candidate for candidate in range(1, level + 1)
                          if candidate % (divisor if divisor > 1 else 1) == first
                          and gcd(candidate, level) == 1)
        lower = divisor * second if quotient > 1 else 0
        true_residue = (1 - lift_first * lower * width) % level
        signed = {unit % level for unit in (*model.group, *(level - unit for unit in model.group))}
        need(true_residue in signed, 'cusp parabolic diamond')
        rows.append((divisor, first, ramification, degree, second, true_residue, width))
    rational = indices[cusp_canonical(level, 1, 1, 0)]
    rational_geometric = geometric_indices[frozenset(
        indices[cusp_diamond(classes[rational], unit, level)] for unit in model.group)]
    base = next(position for position, stable_orbit in enumerate(stable)
                if rational_geometric in stable_orbit)
    need(rows[base][0] == level and rows[base][1] == 1 and rows[base][3] == 1,
         'marked rational cusp')
    bernoulli = []
    for divisor, first, ramification, _, _, _, _ in rows:
        coefficients = []
        for orbit in orbits:
            numerator = 0
            for label in orbit:
                residue = first * label % divisor
                numerator += 6 * residue * residue - 6 * divisor * residue + divisor * divisor
            coefficients.append((numerator, 12 * divisor * ramification))
        bernoulli.append(coefficients)
    index = level * level
    for prime in BASE['prime_powers'](level):
        index = index // (prime * prime) * (prime * prime - 1)
    signed_size = len({unit % level for unit in (*model.group, *(level - unit for unit in model.group))})
    need(sum(exact(level // divisor, ramification, 'cusp width ramification') * degree
             for divisor, _, ramification, degree, _, _, _ in rows) == exact(index, signed_size, 'quotient modular index'),
         'degree-weighted cusp widths versus modular index')
    return rows, bernoulli, base

def addition(model, left, right):
    return model.cosets[model.plus(left, right)]


def times(model, multiplier, point):
    return model.cosets[model._times(multiplier, point)]


def normalized(model):
    reps = {}
    for weight, mask in product(range(12), range(1 << len(model.generators))):
        point = model.cosets[(weight, 0, mask)]
        if point in reps or point not in model.accepted:
            continue
        character = true_word(model.level, model.generators, weight, mask)
        if character is not None:
            need(len(character) == 2 * len(model.group), 'true character domain')
            reps[point] = (weight, mask, character)
    need(set(reps) == model.accepted, 'missing normalized coset')
    return reps


def compact_images(model):
    proper = set()
    parabolics = UNIT_DATA['proper_stabilizer_diamonds'](model.level, model.group)
    for mask in range(1 << len(model.generators)):
        signs = model.cocycle((), mask)
        if signs is not None and model.phases_trivial((), signs) and not any(signs[unit] for unit in parabolics):
            proper.add(model.cosets[(0, 0, mask)])
    need(proper <= model.accepted, 'compact class outside excess')
    return proper


def cyclic_basis(model, orders):
    best = None

    def extend(points, seen, start):
        nonlocal best
        if seen == model.accepted:
            key = (len(points), tuple(orders[point] for point in points), tuple(points))
            if all(orders[larger] % orders[smaller] == 0 for smaller, larger in zip(points, points[1:])):
                if best is None or key < best:
                    best = key
            return
        if best and len(points) >= best[0]:
            return
        remaining = sorted(model.accepted - seen, key=lambda point: (orders[point], point))
        for point in remaining:
            key = (orders[point], point)
            if start and (key <= start or key[0] % start[0]):
                continue
            joined = {addition(model, old, times(model, step, point))
                      for old, step in product(seen, range(orders[point]))}
            if len(joined) == len(seen) * orders[point]:
                extend([*points, point], joined, key)

    extend([], {ZERO}, None)
    need(best is not None, 'no direct cyclic basis')
    return best[2]


def beta(divisor, first, label):
    residue = first * label % divisor
    return Fraction(divisor**2 + 6 * residue * (residue - divisor), 12 * divisor)


def translation_frame(level, eta_scale):
    yang = sum(exponent * beta(level, 1, label) for label, exponent in POTENTIAL)
    eta = Fraction(BASE['eta_code']((1, eta_scale, 0, 1)), 12)
    need((eta - yang) % 1 == 0, 'nontrivial frame translation')
    return yang, eta % 1


def compute(level, supplied, mutation=None, details=None):
    need(level >= 1 and all(gcd(level, unit) == 1 for unit in supplied), 'invalid modular input')
    if level <= 4:
        return {'N': level, 'gens': list(supplied), 'C': [], 'E': [], 'T': [], 'generators': [], 'classes': []}
    model = UNIT_DATA['ArithmeticExcess'](level, supplied)
    reps = normalized(model)
    ordered = sorted(reps)
    orders = {point: next(mult for mult in range(1, len(ordered) + 1) if times(model, mult, point) == ZERO)
              for point in ordered}
    basis_points = cyclic_basis(model, orders)
    orbits = BASE['signed_orbits'](level, model.group)
    coords, bernoulli, base = cusp_model(model, orbits)
    constraints = [(12, [len(orbit) for orbit in orbits]),
                   (model.moment_modulus, [sum(label**2 for label in orbit) for orbit in orbits])]
    for unit in model.generators:
        constraints.append((2, [model.floor_sign(unit, [(label, 1) for label in orbit]) for orbit in orbits]))
    targets = [[orders[point] * reps[point][0], 0,
                *(orders[point] * reps[point][2][unit] for unit in model.generators)] for point in ordered]
    kernel, solutions, index = affine_kernel(constraints, targets)
    need(index == len(model.orbit_image), 'invariant lattice index versus orbit records')
    degrees = [entry[3] for entry in coords]

    def omit(row):
        return row[:base] + row[base + 1:]

    def unit_orders_fraction(vector):
        return [sum(Fraction(weight * numerator, denominator)
                    for weight, (numerator, denominator) in zip(vector, coefficients, strict=True))
                for coefficients in bernoulli]

    def unit_orders(vector):
        row = unit_orders_fraction(vector)
        need(all(value.denominator == 1 for value in row), 'nonintegral rational unit divisor')
        return [value.numerator for value in row]

    relations = []
    for vector in kernel:
        row = unit_orders(vector)
        need(dot(row, degrees) == 0, 'unit divisor degree')
        relations.append(omit(row))
    relatives = []
    for point, orbit_solution in zip(ordered, solutions):
        order, (weight, _, character) = orders[point], reps[point]
        nw = order * weight
        lattice_vector = {label: exponent for orbit, exponent in zip(orbits, orbit_solution, strict=True)
                          for label in orbit}
        for label, exponent in POTENTIAL:
            lattice_vector[label] = lattice_vector.get(label, 0) - nw * exponent
        need(sum(lattice_vector.values()) % 12 == 0 and
             sum(label**2 * exponent for label, exponent in lattice_vector.items()) % model.moment_modulus == 0,
             'relation is not a rational unit')
        invariant_orders = unit_orders_fraction(orbit_solution)
        row, actual_unit = [], []
        for (divisor, first, ramification, _, _, true_residue, _), unit_order in zip(
                coords, invariant_orders, strict=True):
            bit = character[true_residue]
            local_power = exact(ramification * bit, 2, 'incompatible parabolic sign')
            eta_order = Fraction(divisor if mutation != 'wrong-eta' else level // divisor, 12)
            subtraction = 0 if mutation == 'omit-saturation' else order * local_power
            value = (nw * eta_order - subtraction) / ramification - unit_order
            if mutation == 'former-lift':
                former = nw * sum(exponent * beta(divisor, first, label) for label, exponent in POTENTIAL)
                former = (former + order * local_power) / ramification - unit_order
                need(((former - value) / order).denominator == 1, 'former row differs modulo label order')
                value = former
            need(value.denominator == 1, 'nonintegral cusp obstruction')
            row.append(value.numerator)
            if details is not None and weight:
                actual = sum(exponent * beta(divisor, first, label) for label, exponent in lattice_vector.items())
                need(actual.denominator == 1 and actual == ramification * unit_order - nw * sum(
                    exponent * beta(divisor, first, label) for label, exponent in POTENTIAL), 'actual unit order')
                actual_unit.append(actual.numerator)
        need(dot(row, degrees) % order == 0, 'obstruction degree not divisible by class order')
        if mutation != 'former-lift':
            expected = sum(degree * (Fraction(nw * width, 12) - Fraction(order * character[parabolic], 2))
                           for _, _, _, degree, _, parabolic, width in coords)
            need(dot(row, degrees) == expected, 'degree of saturated tensor power')
        relatives.append(omit(row))
        if details is not None and weight:
            details.append((level, supplied, point, weight, order, orbit_solution, invariant_orders,
                            actual_unit, row, base))
    cuspidal_order = abs(BASE['determinant'](relations))
    factors, transformed = smith(relations, cuspidal_order, relatives)
    keep = [pos for pos, factor in enumerate(factors) if factor > 1]
    cuspidal = [factors[pos] for pos in keep]
    ob = {point: [row[pos] % gcd(factors[pos], orders[point]) for pos in keep]
          for point, row in zip(ordered, transformed)}
    excess = [orders[point] for point in basis_points]
    words = {}
    for word in product(*(range(order) for order in excess)):
        dest = ZERO
        for point, power in zip(basis_points, word):
            dest = addition(model, dest, times(model, power, point))
        need(dest not in words, 'dependent excess basis')
        words[dest] = word
        order = orders[dest]
        predicted = [sum(exact(order * power, orders[point], 'unannihilated coordinate') * ob[point][pos]
                         for point, power in zip(basis_points, word)) % gcd(factor, order)
                     for pos, factor in enumerate(cuspidal)]
        need(predicted == ob[dest], 'individual obstruction versus cyclic-basis carry')
    need(set(words) == set(ordered), 'incomplete excess basis')
    block = [[value if pos == col else 0 for col in range(len(cuspidal) + len(excess))]
             for pos, value in enumerate(cuspidal)]
    for pos, point in enumerate(basis_points):
        block.append([*(-value for value in ob[point]),
                      *(orders[point] if other == pos else 0 for other in range(len(excess)))])
    total = cuspidal_order * len(ordered)
    torsion = [value for value in smith(block, total)[0] if value > 1]
    raw = [row + [0] * len(excess) for row in relations]
    for pos, point in enumerate(basis_points):
        raw.append([*(-value for value in relatives[ordered.index(point)]),
                    *(orders[point] if other == pos else 0 for other in range(len(excess)))])
    if mutation == 'split-impostor':
        split = [entry if pos < len(cuspidal) else [0] * len(cuspidal) + entry[len(cuspidal):]
                 for pos, entry in enumerate(block)]
        torsion = [value for value in smith(split, total)[0] if value > 1]
    need([value for value in smith(raw, total)[0] if value > 1] == torsion, 'raw versus reduced torsion presentation')
    compact = compact_images(model)
    need(all(not any(ob[point]) for point in compact), 'compact character has nonzero obstruction')
    return {'N': level, 'gens': list(supplied), 'C': cuspidal, 'E': excess, 'T': torsion,
            'generators': [list(point) for point in basis_points],
            'classes': [{'q': list(point), 'w': reps[point][0], 'mask': reps[point][1], 'word': list(words[point]),
                         'n': orders[point], 'ob': ob[point], 'compact': point in compact, 'lift': not any(ob[point])}
                        for point in ordered if point != ZERO]}


def census(limit, details=None):
    catalog = json.loads((HERE / 'SECOND-CF_TABLE.json').read_bytes())
    need(catalog['bound'] == 400 and len(catalog['nonzero_rows']) == 67 and
         sum(row['level'] <= 200 for row in catalog['nonzero_rows']) == 13, 'pinned input domain')
    for record in catalog['nonzero_rows']:
        if record['level'] <= limit:
            row = compute(record['level'], record['generators'], details=details)
            need([list(ZERO), *(entry['q'] for entry in row['classes'])] == record['accepted'] and
                 [list(ZERO), *(entry['q'] for entry in row['classes'] if entry['compact'])] ==
                 record['proper_pullback_kernel'], 'pinned class labels or compact flags')
            yield row


def render(row):
    return json.dumps(row, separators=(',', ':'), ensure_ascii=True)


def negative_controls():
    def reject(name, reason, operation):
        try:
            operation()
        except ValueError as error:
            need(str(error) == reason, f'wrong rejection for {name}: {error}')
        else:
            raise ValueError(f'accepted mutation: {name}')
        print(f'REJECT {name}: {reason}')

    reject('wrong Smith order', 'Smith determinant or chain', lambda: smith([[2, 0], [0, 6]], 24))
    reject('missing orbit relation', 'inconsistent orbit target', lambda: affine_kernel([(4, [2])], [[1]]))
    reject('nonunit generator', 'invalid modular input', lambda: compute(80, (3, 10)))
    reject('same-order split impostor', 'raw versus reduced torsion presentation',
           lambda: compute(85, (2,), 'split-impostor'))
    reject('unscaled eta at 170', 'nontrivial frame translation', lambda: translation_frame(170, 1))
    reject('width in eta term', 'nonintegral cusp obstruction', lambda: compute(170, (43,), 'wrong-eta'))
    reject('omit cusp saturation', 'degree of saturated tensor power',
           lambda: compute(80, (3, 13), 'omit-saturation'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--level', type=int)
    mode.add_argument('--survey', type=int, choices=(200,))
    mode.add_argument('--nonzero', action='store_true')
    mode.add_argument('--frame', action='store_true')
    mode.add_argument('--compare-earlier', action='store_true')
    mode.add_argument('--controls', action='store_true')
    parser.add_argument('--generators', nargs='*', type=int)
    args = parser.parse_args()
    try:
        need(args.generators is None or args.level is not None, 'generators require one level')
        if args.level is not None:
            print(render(compute(args.level, args.generators or ())))
        elif args.frame:
            yang, eta = translation_frame(170, 170)
            print(f'N=170 w=+1 T: ord(W_X)={yang} eta_multiplier_turns={eta} quotient_turns=0')
        elif args.nonzero:
            details = []
            list(census(200, details))
            need(len(details) == 12, 'nonzero weight class count')
            print('| N; generators | q | (+w,n) | I (orbit coordinates) | beta(I)/e | ord upstairs(v) | D (base included) | base (0-based) |')
            print('|---|---|---|---|---|---|---|---|')
            for level, gens, point, weight, order, vector, orders, actual, row, base in details:
                fields = [f'{level};' + ','.join(map(str, gens)), point, (weight, order), vector, orders, actual, row, str(base)]
                print('| ' + ' | '.join(field if isinstance(field, str) else ','.join(map(str, field)) for field in fields) + ' |')
        elif args.compare_earlier:
            for canonical in census(200):
                former = compute(canonical['N'], canonical['gens'], 'former-lift')
                need(former == canonical, 'earlier versus canonical presentation')
                print(render(former))
        elif args.survey:
            for row in census(args.survey):
                print(render(row), flush=True)
        else:
            negative_controls()
    except ValueError as error:
        print(f'CONTROLLED REFUSAL: {error}')
        return 1
    return 0


try:
    UNIT_DATA = runpy.run_path(HERE / 'second_cf.py')
    BASE = UNIT_DATA['BASE']
    if __name__ == '__main__':
        raise SystemExit(main())
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
