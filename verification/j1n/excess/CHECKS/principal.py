"""principal lattice: certified Eisenstein sections in integral relative Manin symbols."""

from argparse import ArgumentParser
from array import array
from collections import deque
from csv import DictReader
from functools import lru_cache
from math import gcd, lcm, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
FAREY = run_path(str(HERE / 'lib/farey.py'))
need = FAREY['need']
SURVEY = HERE / 'data/survey.tsv'
EXTENDED = ((697, (3,)), (949, (33,)), (1040, (83, 187, 203)))
CONTROLS = ((11, ()), (16, (7,)), (24, (5, 7)), (33, (2,)), (80, (3,)), (85, (4,)))


def units(level):
    return tuple(value for value in range(level) if gcd(value, level) == 1)


def generate(level, supplied):
    group = {1}
    for generator in supplied:
        need(gcd(generator, level) == 1, 'nonunit generator')
        previous = tuple(group)
        power = generator % level
        while power not in group:
            group.update(power * unit % level for unit in previous)
            power = power * generator % level
    return tuple(sorted(group))


class Packing:
    def __init__(self, count, bound):
        self.count = count
        self.width = max(1, (bound.bit_length() + 8) // 8)
        self.half = 1 << (8 * self.width - 1)
        self.bias = self.half * ((1 << (8 * self.width * count)) - 1) // (2 * self.half - 1)

    def pack(self, row):
        need(len(row) == self.count and all(-self.half <= value < self.half for value in row),
             'packed row out of bounds')
        return int.from_bytes(b''.join((value + self.half).to_bytes(self.width, 'little') for value in row),
                              'little') - self.bias

    def unpack(self, packed):
        data = (packed + self.bias).to_bytes(self.width * self.count, 'little')
        return [int.from_bytes(data[pos:pos + self.width], 'little') - self.half
                for pos in range(0, len(data), self.width)]


class Surface:
    def __init__(self, level, generators):
        self.level = level
        self.group = generate(level, (-1, *generators))
        self.ids = array('i', [-1]) * level**2
        self.pairs = []
        for down in range(level):
            common = gcd(down, level)
            for right in range(level):
                if self.ids[down * level + right] != -1 or gcd(right, common) != 1:
                    continue
                index = len(self.pairs)
                self.pairs.append((down, right))
                for unit in self.group:
                    key = (down * unit % level) * level + right * unit % level
                    need(self.ids[key] == -1, 'primitive row stabilizer')
                    self.ids[key] = index
        self.reverse = [self.lookup(right, -down) for down, right in self.pairs]
        rotation = [self.lookup(right, -down - right) for down, right in self.pairs]
        triangle_ids = [-1] * len(rotation)
        triangle_count = 0
        for pos, target in enumerate(rotation):
            need(self.reverse[self.reverse[pos]] == pos and rotation[rotation[target]] == pos, 'Manin relations')
            if triangle_ids[pos] < 0:
                for elem in {pos, target, rotation[target]}:
                    triangle_ids[elem] = triangle_count
                triangle_count += 1
        oriented = [pos for pos, target in enumerate(self.reverse) if pos < target]
        self.dual = [(triangle_ids[pos], triangle_ids[self.reverse[pos]]) for pos in oriented]
        self.tree = FAREY['spanning'](self.dual, triangle_count)
        self.oriented = oriented
        tree_edges = {edge for _, _, edge, _ in self.tree[1:]}
        self.chords = [idx for idx in range(len(oriented)) if idx not in tree_edges]
        self.edge_id = [0] * len(rotation)
        for idx, pos in enumerate(oriented, 1):
            self.edge_id[pos], self.edge_id[self.reverse[pos]] = idx, -idx
        self.cusp_ids = {}
        cusp_keys = []
        for down in range(level):
            common = gcd(down, level)
            for top in range(common):
                if gcd(top, common) != 1 or (top, down) in self.cusp_ids:
                    continue
                orbit = {(top * pow(unit, -1, level) % common, down * unit % level) for unit in self.group}
                cusp_keys.append(min(orbit))
                self.cusp_ids.update(dict.fromkeys(orbit, len(cusp_keys) - 1))
        self.cusps = cusp_keys
        need(self.cusps[0] == (1, 0), 'rational infinity')
        ends = [self.cusp_ids[pow(right, -1, gcd(down, level)), down] for down, right in self.pairs]
        self.boundaries = [(ends[self.reverse[pos]], ends[pos]) for pos in (oriented[idx] for idx in self.chords)]
        visited = set()
        endpoint_seen = set()
        for pos in range(len(rotation)):
            if pos not in visited:
                current = pos
                need(ends[pos] not in endpoint_seen, 'duplicate parabolic label')
                endpoint_seen.add(ends[pos])
                while current not in visited:
                    need(ends[current] == ends[pos], 'parabolic cusp moves')
                    visited.add(current)
                    down, right = self.pairs[current]
                    current = self.lookup(down, down + right)
                need(current == pos, 'parabolic cycle')
        need(len(endpoint_seen) == len(cusp_keys), 'missing cusp')
        genus_twice = len(self.chords) - len(self.cusps) + 1
        need(genus_twice >= 0 and genus_twice % 2 == 0 and 6 * genus_twice ==
             12 + len(rotation) - 3 * sum(pos == dest for pos, dest in enumerate(self.reverse)) -
             4 * sum(pos == dest for pos, dest in enumerate(rotation)) - 6 * len(cusp_keys), 'coarse genus')
        self.genus = genus_twice // 2

    def lookup(self, down, right):
        pos = self.ids[(down % self.level) * self.level + right % self.level]
        need(pos >= 0, 'nonprimitive Manin edge')
        return pos

    def reduce(self, rows):
        potential = [0] * len(self.tree)
        for child, parent, edge, sign in self.tree[1:]:
            potential[child] = potential[parent] + sign * rows[edge]
        return [rows[idx] + potential[self.dual[idx][0]] - potential[self.dual[idx][1]] for idx in self.chords]

    def boundary(self, rows):
        result = [0] * len(self.cusps)
        for value, (start, end) in zip(rows, self.boundaries, strict=True):
            result[start] -= value
            result[end] += value
        need(sum(result) == 0, 'relative degree')
        return result

    def permutations(self):
        level = self.level
        generators = []
        current = (1,)
        for unit in units(level):
            if unit not in current:
                generators.append(unit)
                current = generate(level, generators)
        need(current == units(level), 'incomplete Galois action')
        return [[self.cusp_ids[top, down * unit % level] for top, down in self.cusps] for unit in generators]

    def hecke(self, prime, rows):
        need(self.level % prime and len(rows) == len(self.chords), 'bad Hecke application')
        edges = [0] * len(self.oriented)
        matrices = FAREY['heilbronn'](prime)
        for value, idx in zip(rows, self.chords):
            down, right = self.pairs[self.oriented[idx]]
            for top, side, left, bottom in matrices:
                target = self.edge_id[self.lookup(down * top + right * left, down * side + right * bottom)]
                if target > 0:
                    edges[target - 1] += value
                elif target < 0:
                    edges[-target - 1] -= value
        return self.reduce(edges)


def polynomial_seed(level):
    def square(first):
        return level**2 + 6 * first * (first - level)

    def cross(first, second):
        if not first or not second:
            return 0
        return -3 * (2 * first - level) * (2 * second - level)

    def face(first, second):
        third = (-first - second) % level
        return 2 * (cross(first, second) - square(second)) + cross(second, third) - square(third)

    return [3 * cross(first, second) - face(first, second) + face(second, -first % level)
            for first in range(level) for second in range(level)]


@lru_cache(maxsize=1)
def seed_data(level):
    return polynomial_seed(level), {}


def trial(surface):
    level = surface.level
    values, cache = seed_data(level)
    common = [gcd(idx, level) for idx in range(level)]
    labels = [(first, second) for first in range(level) for second in range(common[first]) if first or second]
    bucket = {}
    reps = []
    for key in labels:
        if key not in bucket:
            first, second = key
            orbit = {(unit * first % level, pow(unit, -1, level) * second % common[first]) for unit in surface.group}
            bucket.update(dict.fromkeys(orbit, len(reps)))
            reps.append(min(orbit))
    packing = Packing(len(reps), 500 * level**4 * (2 + len(surface.pairs))**2)
    edge_weights = [None] * len(surface.pairs)
    all_units = units(level)
    for pos, (down, right) in enumerate(surface.pairs):
        if edge_weights[pos] is not None:
            continue
        projective = min((down * unit % level, right * unit % level) for unit in all_units)
        lower, last = projective
        if projective not in cache:
            top = next(value for value in range(level) if (value * last - 1) % common[lower] == 0)
            reduced = level // common[lower]
            side = (top * last - 1) // common[lower] * pow(lower // common[lower], -1, reduced) % reduced
            need((top * last - side * lower) % level == 1, 'projective lift determinant')
            sums = array('q')
            for first in range(level):
                divisor = common[first]
                partial = [0] * divisor
                base_x, base_y = first * top, first * side
                for second in range(level):
                    partial[second % divisor] += values[((base_x + second * lower) % level) * level +
                                                        (base_y + second * last) % level]
                sums.extend(partial if first else partial[1:])
            cache[projective] = sums
        sums = cache[projective]
        for unit in all_units:
            target = surface.lookup(unit * lower, unit * last)
            if edge_weights[target] is not None:
                continue
            inverse = pow(unit, -1, level)
            combined = [0] * len(reps)
            for idx, (first, second) in enumerate(labels):
                combined[bucket[unit * first % level, inverse * second % common[first]]] += sums[idx]
            edge_weights[target] = packing.pack(combined)
    need(all(value == -edge_weights[other] for value, other in zip(edge_weights, surface.reverse)), 'seed reversal')
    reduced = surface.reduce([edge_weights[pos] for pos in surface.oriented])
    boundary = [packing.unpack(value) for value in surface.boundary(reduced)[1:]]
    chosen = independent(boundary)
    rows = [[line[col] for col in chosen] for line in map(packing.unpack, reduced)]
    return rows, [[line[col] for col in chosen] for line in boundary]


def independent(rows):
    for prime in (65537, 1000003, 1000033):
        basis = {}
        selected = []
        for idx, column in enumerate(zip(*rows)):
            residual = [value % prime for value in column]
            for pos in sorted(basis):
                mult = residual[pos]
                if mult:
                    residual = [(value - mult * other) % prime for value, other in zip(residual, basis[pos])]
            pos = next((key for key, value in enumerate(residual) if value), None)
            if pos is not None:
                scalar = pow(residual[pos], -1, prime)
                basis[pos] = [value * scalar % prime for value in residual]
                selected.append(idx)
                if len(selected) == len(rows):
                    return selected
    raise ValueError('trial cusp boundaries have not certified full rank')


def inverse(matrix):
    size = len(matrix)
    work = [row + [int(pos == idx) for idx in range(size)] for pos, row in enumerate(matrix)]
    previous = 1
    for idx in range(size - 1):
        selected = next((pos for pos in range(idx, size) if work[pos][idx]), None)
        need(selected is not None, 'singular section boundary')
        work[idx], work[selected] = work[selected], work[idx]
        base = work[idx]
        for row in work[idx + 1:]:
            mult = row[idx]
            row[idx + 1:] = [(base[idx] * value - mult * other) // previous
                             for value, other in zip(row[idx + 1:], base[idx + 1:])]
        previous = base[idx]
    denominator = abs(work[-1][size - 1])
    need(denominator > 0, 'zero determinant')
    output = [None] * size
    for idx in reversed(range(size)):
        row = work[idx]
        column = [denominator * value for value in row[size:]]
        for mult, solved in zip(row[idx + 1:size], output[idx + 1:]):
            if mult:
                column = [value - mult * other for value, other in zip(column, solved)]
        output[idx] = [value // row[idx] for value in column]
    common = gcd(denominator, *(gcd(*row) for row in output))
    return denominator // common, [[value // common for value in row] for row in output]


def sections(surface, mutation=''):
    trial_rows, boundary = trial(surface)
    denominator, inverse_rows = inverse(boundary)
    width = len(boundary)
    bound = width * max(abs(value) for row in inverse_rows for value in row) * max(
        abs(value) for row in trial_rows for value in row)
    bound = max(bound, denominator) * (len(surface.chords) + 1)**3 * 1000
    packing = Packing(width, bound)
    columns = [packing.pack(row) for row in inverse_rows]
    rows = [sum(value * item for value, item in zip(row, columns) if value) for row in trial_rows]
    identity = [packing.pack([denominator * int(idx == col) for col in range(width)]) for idx in range(width)]
    need(surface.boundary(rows)[1:] == identity, 'section is not right inverse to boundary')
    data = [packing.unpack(row) for row in rows]
    common = gcd(denominator, *(gcd(*row) for row in data))
    denominator //= common
    data = [[value // common for value in row] for row in data]
    if mutation == 'section':
        data[0][0] += 1
    prime = next(value for value in (7, 11, 13, 17, 19, 23) if surface.level % value)
    packing = Packing(width, max(denominator, max(abs(value) for row in data for value in row)) *
                      (len(surface.pairs) + 1)**3 * 1000)
    action = surface.hecke(prime, [packing.pack(row) for row in data])
    scale = surface.boundary(action)
    orbit_action = []
    for row in scale:
        raw = packing.unpack(row)
        need(all(value % denominator == 0 for value in raw), 'Hecke boundary not integral')
        orbit_action.append([value // denominator for value in raw])
    targets = [packing.pack(row) for row in orbit_action[1:]]
    need(action == [sum(value * other for value, other in zip(row, targets) if value) for row in data],
         'Hecke does not preserve proposed section')
    level = surface.level
    perm_top = [surface.cusp_ids[top * pow(prime, -1, level) % gcd(down, level), down] for top, down in surface.cusps]
    perm_down = [surface.cusp_ids[top, down * prime % level] for top, down in surface.cusps]
    predicted = [[0] * width for _ in surface.cusps]
    for col in range(width):
        for perm, coeff in ((perm_top, 1), (perm_down, prime)):
            predicted[perm[col + 1]][col] += coeff
            predicted[perm[0]][col] -= coeff
    need(orbit_action == predicted, 'Hecke boundary differs from its two cusp permutations')
    return denominator, data, prime


def prime_divisors(value):
    result = []
    divisor = 2
    while divisor * divisor <= value:
        if not value % divisor:
            result.append(divisor)
            while not value % divisor:
                value //= divisor
        divisor += 1
    return result + ([value] if value > 1 else [])


class LocalSpan:
    def __init__(self, prime, modulus, width):
        self.prime, self.modulus, self.width = prime, modulus, width
        self.shift = (4 * modulus**2 + modulus).bit_length() + 1
        self.stride = (2 * self.shift + 15) // 8
        self.bits = 8 * self.stride
        self.mask = (1 << self.bits) - 1
        self.ones = ((1 << (width * self.bits)) - 1) // self.mask
        self.bias = self.ones * modulus**2
        self.inverse = (1 << self.shift) // modulus
        self.top = modulus.bit_length() + 2
        self.flag = self.ones << self.top
        self.smallmask = self.ones * ((1 << self.top) - 1)
        self.offset = self.ones * ((1 << self.top) - modulus)
        self.andmask = self.ones * (modulus - 1)

    def reduce(self, value):
        if self.prime == 2:
            return value & self.andmask
        approx = ((value * self.inverse) >> self.shift) & self.smallmask
        small = value - self.modulus * approx
        return small - self.modulus * (((small + self.offset) & self.flag) >> self.top)

    def pack(self, row):
        need(len(row) == self.width, 'ragged local row')
        return int.from_bytes(b''.join((value % self.modulus).to_bytes(self.stride, 'little') for value in row), 'little')

    def order(self, rows):
        work = {val for row in rows if (val := self.pack(row))}
        order = 1
        for pos in range(self.width):
            if not work:
                break
            shift = pos * self.bits
            best, pivot = self.modulus, 0
            for value in work:
                entry = (value >> shift) & self.mask
                if entry and (divisor := gcd(entry, self.modulus)) < best:
                    best, pivot = divisor, value
                    if best == 1:
                        break
            if not pivot:
                continue
            work.remove(pivot)
            unit = pow(((pivot >> shift) & self.mask) // best, -1, self.modulus)
            pivot = self.reduce(unit * pivot)
            need(((pivot >> shift) & self.mask) == best, 'bad local pivot normalization')
            residual = set()
            for value in work:
                entry = (value >> shift) & self.mask
                item = self.reduce(self.bias + value - (entry // best) * pivot) if entry else value
                if item:
                    residual.add(item)
            if best != 1 and (wrap := self.reduce((self.modulus // best) * pivot)):
                residual.add(wrap)
            work = residual
            order *= self.modulus // best
        need(not work, 'unreduced local rows')
        return order


def orbits_of(perms, width):
    need(all(sorted(perm) == list(range(width + 1)) and perm[0] == 0 for perm in perms),
         'invalid Galois permutation or nonrational base')
    remaining = set(range(1, width + 1))
    result = []
    while remaining:
        start = min(remaining)
        seen = {start}
        queue = deque([start])
        while queue:
            source = queue.popleft()
            for perm in perms:
                if (target := perm[source]) not in seen:
                    seen.add(target)
                    queue.append(target)
        need(seen <= remaining, 'overlapping Galois orbits')
        remaining -= seen
        result.append(tuple(sorted(pos - 1 for pos in seen)))
    return result


def witness(rows, stable, differences, prime, modulus, denominator, stable_order):
    width = len(rows[0])
    power, remain = 0, modulus
    while remain > 1:
        power += 1
        remain //= prime
    exponents, _, transforms = FAREY['diagonal'](differences, prime, power, track=True)
    exponents.extend([power] * (width - len(exponents)))
    for exponent, source in zip(exponents, transforms, strict=True):
        if not exponent:
            continue
        vector = [(modulus // prime**exponent) * value % modulus for value in source]
        need(all(sum(left * right for left, right in zip(row, vector)) % modulus == 0
                 for row in differences), 'bad fixed kernel generator')
        period = [sum(left * right for left, right in zip(row, vector)) for row in rows]
        enlarged = LocalSpan(prime, modulus, len(stable[0]) + 1).order(
            [row + [value] for row, value in zip(stable, period)])
        if enlarged > stable_order:
            lifted = [value * (denominator // modulus) for value in vector]
            need(all(sum(left * right for left, right in zip(row, lifted)) % denominator == 0
                     for row in differences), 'local witness fails globally')
            return [-sum(lifted)] + lifted
    raise ValueError('failed to exhibit a fixed non-stable divisor')


def compare(denominator, rows, perms, gamma_order):
    width = len(rows[0])
    need(denominator > 0 and gamma_order > 0 and width and all(len(row) == width for row in rows),
         'invalid geometric period matrix')
    orbits = orbits_of(perms, width)
    offsets = [[target - 1 for target in perm[1:]] for perm in perms]
    delta = [[row[other] - value for value, other in zip(row, perm)] for perm in offsets for row in rows]
    stable = [[sum(row[idx] for idx in orbit) for orbit in orbits] for row in rows]
    outcomes, witnesses = [], []
    for prime in prime_divisors(gcd(denominator, gamma_order)):
        modulus, residual = 1, denominator
        while not residual % prime:
            modulus *= prime
            residual //= prime
        span = LocalSpan(prime, modulus, width)
        group = span.order(rows)
        moving = span.order(delta)
        need(span.order([*rows, *delta]) == group, 'Galois does not preserve principal lattice')
        stable_order = LocalSpan(prime, modulus, len(orbits)).order(stable)
        quotient, remainder = divmod(group, moving * stable_order)
        need(not remainder and quotient >= 1, 'nonintegral fixed/stable index')
        outcomes.append((prime, group, moving, stable_order, quotient))
        if quotient > 1:
            witnesses.append(witness(rows, stable, delta, prime, modulus, denominator, stable_order))
    return len(orbits) + 1, outcomes, witnesses


def cases():
    with SURVEY.open() as source:
        table = list(DictReader(source, delimiter='\t'))
    need(len(table) == 4446 and max(int(row['N']) for row in table) == 400, 'wrong row domain')
    result = []
    for row in table:
        if row['E'] != '-':
            gens = tuple(map(int, row['H_generators'].split(',')))
            need(gens[0] == -1, 'unsigned row key')
            result.append((int(row['N']), gens[1:]))
    keys = {(level, generate(level, (-1, *gens))) for level, gens in result}
    need(len(result) == len(keys) == 67, 'wrong nonzero row coverage')
    need(not any((level, generate(level, (-1, *gens))) in keys for level, gens in CONTROLS), 'positive control in target set')
    return result


def report(level, gens):
    surface = Surface(level, gens)
    denominator, rows, prime = sections(surface)
    count, tests, witnesses = compare(denominator, rows, surface.permutations(), len(units(level)))
    data = ';'.join(':'.join(map(str, result)) for result in tests) or '-'
    print(level, ','.join(map(str, gens)) or '-', surface.genus, len(surface.cusps), count, prime,
          denominator, data, 'FIXED-NONSTABLE' if witnesses else 'EQUAL', sep='\t', flush=True)
    for vector in witnesses:
        print('DIVISOR', level, gens, [(label, coeff) for label, coeff in zip(surface.cusps, vector) if coeff], flush=True)


def controls():
    from itertools import product
    from random import Random
    random = Random(32167)
    for prime, power in ((2, 3), (3, 2), (5, 1), (7, 1)):
        modulus = prime**power
        for _ in range(12):
            rows = [[random.randrange(-modulus, modulus) for _ in range(3)] for _ in range(4)]
            exact = {tuple(sum(value * other for value, other in zip(row, col)) % modulus for row in rows)
                     for col in product(range(modulus), repeat=3)}
            need(len(exact) == LocalSpan(prime, modulus, 3).order(rows), 'local span vs enumeration')
    print('PASS 48 local image orders against exhaustive enumeration')
    _, tests, witnesses = compare(4, [[1, -1]], [[0, 2, 1]], 2)
    need(tests == [(2, 4, 2, 1, 2)] and len(witnesses) == 1 and sum(witnesses[0]) == 0 and
         (witnesses[0][1] - witnesses[0][2]) % 4 == 2, 'planted fixed non-stable class was not reported')
    print('PLANTED FIXED-NONSTABLE: (O,A,B) coefficients', witnesses[0], '; [A-O]=1, [B-O]=-1 mod 4; fixed/stable=2')
    for name, reason, operation in (
        ('invalid action', 'Galois does not preserve principal lattice', lambda: compare(4, [[1, 2]], [[0, 2, 1]], 2)),
        ('missing boundary rank', 'trial cusp boundaries have not certified full rank', lambda: independent([[2, 2], [0, 0]])),
        ('false Eisenstein lift', 'Hecke boundary not integral', lambda: sections(Surface(11, ()), 'section')),
    ):
        try:
            operation()
        except ValueError as error:
            need(str(error) == reason, 'unexpected control rejection: ' + str(error))
            print('REJECT', name, ':', reason)
        else:
            raise ValueError('accepted ' + name)
    control = run_path(str(HERE / 'surface.py'))
    for level, gens, good_prime in ((11, (), 23), (24, (5, 7), 73), (33, (2,), 67)):
        surface = Surface(level, gens)
        denominator, full, _ = sections(surface)
        other = control['Surface'](level, surface.group)
        denom, paths = control['CERT']['periods'](other, good_prime)
        need(set(surface.cusps) == set(other.cusps) and denominator == denom, 'separate Manin-model denominator')
        cols = [surface.cusp_ids[key] - 1 for key in other.cusps[1:]]
        index_by_pair = {surface.pairs[surface.oriented[edge]]: idx for idx, edge in enumerate(surface.chords)}
        locations = [index_by_pair[other.pairs[other.chords[idx]]] for idx in other.absolute]
        need(all((full[idx][col] + right) % denom == 0 for idx, path in zip(locations, paths)
                 for col, right in zip(cols, path)), 'separate compact Hecke solve differs')
        print(f'PASS exact compact Hecke solve N={level} r={good_prime} all cusp coordinates, denominator={denom}')


if __name__ == '__main__':
    parser = ArgumentParser()
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--controls', action='store_true')
    modes.add_argument('--extended', action='store_true')
    modes.add_argument('--zero', action='store_true')
    modes.add_argument('--row', nargs='+', type=int)
    arguments = parser.parse_args()
    if arguments.controls:
        controls()
    else:
        selection = EXTENDED if arguments.extended else CONTROLS if arguments.zero else (
            [(arguments.row[0], tuple(arguments.row[1:]))] if arguments.row else cases())
        print('N\tgens_plus_sign\tgenus\tcusps\torbits\tHecke\tperiod_denominator\tp:A:image_delta:stable:F/stable\tverdict')
        for level, gens in selection:
            report(level, gens)
