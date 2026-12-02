"""Decide the native level-63 cosets and certify the remaining level-54 plane."""

from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
ROWS = run_path(str(HERE / 'rows.py'))
SYMBOLS, CERT, RED, FAREY, need = (ROWS[name] for name in ('SYMBOLS', 'CERT', 'RED', 'FAREY', 'need'))
transpose, integer_product = FAREY['transpose'], CERT['matmul']
power, modulus = 5, 243


def require_shape(matrix, height, width):
    need(len(matrix) == height and all(len(row) == width for row in matrix), 'matrix shape')


def multiply(left, right):
    need(bool(left) and bool(right), 'empty matrix')
    require_shape(left, len(left), len(right))
    require_shape(right, len(right), len(right[0]))
    return RED['compose'](left, right, modulus)


def size(matrix):
    return 3 ** FAREY['log_image'](matrix, 3, power) if matrix else 1


def annihilator(columns):
    rows, _ = RED['null'](transpose(columns), 3, power)
    need(size(rows) * size(columns) == modulus ** len(columns), 'incomplete annihilator')
    return rows


def add(left, right, scale=1):
    require_shape(right, len(left), len(left[0]))
    return [[top + scale * bottom for top, bottom in zip(first, second)] for first, second in zip(left, right)]


def primary(raw, denominator):
    part = gcd(modulus, denominator)
    need(denominator > 0 and denominator // part % 3 != 0, 'short cusp precision')
    scalar = (modulus // part) * pow(denominator // part, -1, modulus)
    return [[scalar * entry % modulus for entry in row] for row in raw]


def vanishes(matrix):
    return not any(map(any, matrix))


def kernel(rows, lower, expected_index):
    need(vanishes(multiply(rows, lower)), 'upper test loses native cusp')
    basis, factors = RED['null'](rows, 3, power, True)
    need(prod(factors) == size(lower) * expected_index and max(factors) < modulus, 'upper order or precision')
    return basis


def native_operator(curve, conjugation, prime):
    need(SYMBOLS['prime'](prime) and curve.level % prime != 0 and prime != 3, 'not a good prime')
    base = SYMBOLS['upper_operator'](curve, prime)
    if prime % 3 == 1:
        return base
    change = CERT['operator'](curve, [(prime, 0, 0, prime, 1), (1, 0, 0, 1, prime)])
    return add(add(base, change), integer_product(change, conjugation), -1)


def source(second):
    curve, orbits, permutations = ROWS['field_and_surface'](3, second)
    denominator, raw, _, factors, _, fixed = ROWS['cusp_data'](curve, 3, orbits, permutations)
    expected = {18: [3, 3, 3, 3, 63, 63, 63], 21: [3, 3, 3, 3, 21, 2184, 8736, 8736]}[second]
    need(factors == expected and fixed == prod(expected), 'source fixed or stable group')
    geom = primary(raw, denominator)
    native = SYMBOLS['orbit_matrix'](geom, orbits)
    rational = SYMBOLS['orbit_matrix'](geom, curve.orbits(1)[0])
    conjugation = CERT['operator'](curve, [(-1, 0, 0, 1, 1)])
    split = ROWS['primes'](3, curve.level, 6)
    inert = [prime for prime in range(2, 43) if prime % 3 == 2 and curve.level % prime and SYMBOLS['prime'](prime)][:6]
    stack = [row for prime in split + inert for row in native_operator(curve, conjugation, prime)]
    print(f'(3,{second}) g={curve.genus} C={factors} |C|=|A^GK|={fixed} '
          f'|A3|={size(geom)} |C3|={size(native)} |CQ3|={size(rational)}')
    print('  split:', *split, '; inert:', *inert)
    return curve, geom, native, rational, conjugation, stack


def cosets(basis, native, upper):
    need(len(basis) == 2 and size(transpose(upper)) == 9 * size(native), 'not a plane')
    need(vanishes(multiply(annihilator(transpose(upper)), transpose(basis))), 'representative outside upper')
    points = {(first, second): [(first * left + second * right) % modulus for left, right in zip(*basis)]
              for first, second in product(range(3), repeat=2)}
    syndromes = transpose(multiply(annihilator(native), transpose(list(points.values()))))
    need(len(set(map(tuple, syndromes))) == 9 and all(3 * coord % modulus == 0 for row in syndromes for coord in row),
         'representatives do not exhaust the plane')
    for index, vector in enumerate(basis, 1):
        divisor = gcd(modulus, *vector)
        print(f'  v{index}=[{",".join(str(value // divisor) for value in vector)}]/{modulus // divisor}')
    return points


def reject(label, expected, function):
    try:
        function()
    except ValueError as error:
        need(str(error) == expected, 'wrong rejection for ' + label + ': ' + str(error))
    else:
        raise ValueError('accepted mutation: ' + label)
    print('  REJECT', label)


def check_cusp_map(action, source_cusps, target_cusps, permutation):
    expected = [[(row[index] - row[permutation[0]]) % modulus for index in permutation] for row in target_cusps]
    need(multiply(action, source_cusps) == expected, 'map does not carry cusp periods')


def path_action(curve, matrix, target=None):
    target = curve if target is None else target
    level = target.level
    top, side, lower, bottom = matrix

    @lru_cache(None)
    def path(numerator, denominator):
        older, previous = (0, 1), (1, 0)
        total = 0
        while denominator:
            digit, remainder = divmod(numerator, denominator)
            point = tuple(digit * newer + former for former, newer in zip(older, previous))
            determinant = point[0] * previous[1] - point[1] * previous[0]
            need(abs(determinant) == 1, 'nonadjacent Farey endpoints')
            total += target.raw[(point[1] % level) * level + ((determinant * previous[1]) % level)]
            older, previous, numerator, denominator = previous, point, denominator, remainder
        return total

    def endpoint(numerator, denominator):
        first, second = FAREY['fraction'](top * numerator + side * denominator, lower * numerator + bottom * denominator)
        return path(first, second), target.cusp_index[target.key(first, second)]

    values, permutation = [], {}
    for index, pair in enumerate(curve.pairs):
        first, second = FAREY['BASE']['representative_with_bottom_row'](pair, curve.level)
        end, start = [endpoint(numerator, denominator) for numerator, denominator in zip(first, second)]
        for before, after in zip(curve.endpoints[index], (start[1], end[1])):
            need(permutation.setdefault(before, after) == after, 'map not well defined on cusps')
        values.append(end[0] - start[0])
    curve.verify_relations(values)
    relative = [values[symbol] for symbol in curve.chords]
    paths = [0] * len(curve.cusps)
    for child, parent, edge, sign in curve.tree[1:]:
        paths[child] = paths[parent] + sign * relative[edge]
    cycles = [relative[edge] + paths[curve.endpoints[curve.chords[edge]][0]] - paths[curve.endpoints[curve.chords[edge]][1]]
              for edge in curve.absolute]
    compact, boundary = target.split(cycles)
    need(vanishes(boundary), 'left action leaves compact homology')
    return transpose(compact), [permutation[index] for index in range(len(curve.cusps))]


def projected_cycles(curve, target):
    need(curve.level == target.level and set(curve.subgroup) < set(target.subgroup), 'not a diamond quotient')
    edges = [curve.endpoints[index] for index in curve.chords]
    values = [target.raw[first * curve.level + second] for first, second in curve.pairs]
    curve.verify_relations(values)
    relative = [values[index] for index in curve.chords]
    cycles = []
    for free in curve.absolute:
        start, end = edges[free]
        charge = [0] * len(curve.cusps)
        charge[end] += 1
        charge[start] -= 1
        value = relative[free]
        for child, parent, edge, _ in reversed(curve.tree[1:]):
            need(set(edges[edge]) == {child, parent}, 'boundary tree')
            flow = -charge[child] if edges[edge][1] == child else charge[child]
            value += flow * relative[edge]
            charge[parent] += charge[child]
        need(charge[0] == 0, 'unbalanced path')
        cycles.append(value)
    compact, boundary = target.split(cycles)
    need(vanishes(boundary), 'push is not compact')
    return transpose(compact)


def local_saturation(target, geom, prime):
    need(prime > 3 and SYMBOLS['prime'](prime) and target.level % prime and prime % 3 == 1, 'bad split reduction')
    permutation = target.permutation(prime)
    differences = [[row[index] - entry for index, entry in zip(permutation, row)] for row in geom]
    need(size(differences) == 1, 'Frobenius moves geometric 3-cusps')
    total = SYMBOLS['reduction_order'](target, prime, SYMBOLS['upper_operator'](target, prime))
    geom_order = size(geom)
    need(total % geom_order == 0 and total // geom_order % 3 != 0, 'local 3-part is not exhausted by cusps')
    return total


def trivial_diamond(curve, prime):
    dimension = 2 * curve.genus
    need(prime % curve.level in curve.subgroup and CERT['operator'](curve, [(prime, 0, 0, prime, 1)]) ==
         [[int(row == column) for column in range(dimension)] for row in range(dimension)], 'diamond is not trivial')


def level_63():
    curve, geom, native, _, _, stack = source(21)
    upper = kernel(stack, native, 9)
    orders, basis = RED['quotient_basis'](upper, native, 3, power)
    need(orders == [3, 3] and size(geom) == 3**16 and size(native) == 3**8, '63 source groups')
    need(all(3 * entry % modulus == 0 for row in upper for entry in row), '63 upper is not killed by three')
    points = cosets(basis, native, upper)
    group = tuple(unit for unit in SYMBOLS['units'](63) if unit % 7 in (1, 6))
    target = SYMBOLS['Surface'](63, group)
    need(target.genus == 13 and len(group) == 2 * len(curve.subgroup), '63 quotient geometry')
    orbits, generators = target.orbits(3)
    denominator, raw, _, _, _, _ = ROWS['cusp_data'](target, 3, orbits, generators)
    target_geom = primary(raw, denominator)
    target_native = SYMBOLS['orbit_matrix'](target_geom, orbits)
    differences = [[row[index] - entry for index, entry in zip(permutation, row)]
                   for permutation in generators for row in target_geom]
    need(size(target_geom) == 81 and size(target_native) == 9 and size(differences) == 9, 'target fixed 3-cusps')
    need(all(3 * entry % modulus == 0 for row in target_geom for entry in row), 'target geometric 3-cusp exponent')
    trivial_diamond(target, 13)
    total = local_saturation(target, target_geom, 13)
    need(total == 1255512796102656, '13-point count')
    print(f'  (7;63) g=13 |A3|=81 |A3^GK|=|C3|=9; #J(F13)={total}=81*{total // 81}')
    action, perm = path_action(curve, (1, 0, 0, 1), target)
    need(action == projected_cycles(curve, target), 'continued fractions versus direct projection')
    check_cusp_map(action, geom, target_geom, perm)
    need(vanishes(multiply(annihilator(target_native), multiply(action, native))), 'push loses native cusps')
    separators = [[2, 2, 0, 2, 1] + [0] * 21, [0, 1, 1] + [0] * 23]
    need(vanishes(multiply(separators, target_geom)), 'separator does not kill all geometric 3-cusps')
    syndromes = transpose(multiply(separators, multiply(action, transpose(list(points.values())))))
    for (name, _), syndrome in zip(points.items(), syndromes):
        first, second = name
        expected = [(2 * first) % 3, (first + second) % 3]
        need(syndrome == [81 * entry for entry in expected] and (any(syndrome) == any(name)), 'wrong pushed coset')
        print(f'  {name} -> {tuple(expected)}: ' + ('NOT K-RATIONAL' if any(name) else 'C'))
    damaged = [row[:] for row in action]
    damaged[0][0] += 1
    reject('changed push matrix', 'map does not carry cusp periods', lambda: check_cusp_map(damaged, geom, target_geom, perm))
    reject('replace split prime 13 by 19', 'Frobenius moves geometric 3-cusps', lambda: local_saturation(target, target_geom, 19))
    print('  native torsion = stable cuspidal group, order 283519019556864.')
