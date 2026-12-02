"""Relative open Picard groups of intermediate modular curves over the rationals."""

import argparse
from collections import deque
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from math import gcd, prod


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def fold(value, level):
    return min(value % level, -value % level)


def prime_powers(number):
    remaining = number
    result = {}
    for divisor in range(2, number + 1):
        if divisor * divisor > remaining:
            break
        while remaining % divisor == 0:
            result[divisor] = result.get(divisor, 0) + 1
            remaining //= divisor
    if remaining > 1:
        result[remaining] = 1
    return result


def diamonds(level, supplied):
    all_units = sorted({fold(unit, level) for unit in range(level) if gcd(unit, level) == 1})
    group, basis = {1}, []
    for unit in all_units if supplied is None else supplied:
        require(gcd(unit, level) == 1, 'nonunit diamond')
        unit = fold(unit, level)
        if unit in group:
            continue
        basis.append(unit)
        subgroup = set(group)
        power = unit
        while power not in subgroup:
            group.update(fold(power * element, level) for element in subgroup)
            power = fold(power * unit, level)
    if supplied is None:
        require(group == set(all_units), 'full diamond group')
    return tuple(sorted(group)), tuple(basis)


def signed_orbits(level, group):
    unseen = set(range(1, level//2+1))
    orbits = []
    while unseen:
        index = min(unseen)
        orbit = {fold(unit*index, level) for unit in group}
        require(orbit <= unseen, 'signed orbit partition')
        unseen -= orbit
        orbits.append(tuple(sorted(orbit)))
    return orbits


def multiply(left, right):
    top, side, lower, bottom = left
    head, edge, base, foot = right
    return (top*head + side*base, top*edge + side*foot,
            lower*head + bottom*base, lower*edge + bottom*foot)


def inverse(matrix):
    top, side, lower, bottom = matrix
    require(top*bottom - side*lower == 1, 'unimodular representative')
    return bottom, -side, -lower, top


def eta_code(matrix):
    top, side, lower, bottom = matrix
    require(top*bottom - side*lower == 1, 'scaled matrix determinant')
    code = 0
    while lower:
        quotient = top // lower
        code += 3 + quotient
        top, side, lower, bottom = -lower, -bottom, top-quotient*lower, side-quotient*bottom
    return (code + (side if top == 1 else 6-side)) % 12


def elliptic_lifts(level, group):
    signed = set(group) | {(-unit) % level for unit in group}
    inversion, translation = (0, -1, 1, 0), (1, 1, 0, 1)
    rotation = multiply(inversion, translation)
    possible = []
    for trace, matrix, order in [(0, inversion, 2), (1, rotation, 3)]:
        if any((unit*unit - trace*unit + 1) % level == 0 for unit in signed):
            possible.append((matrix, order))
    if not possible:
        return []

    def coset(matrix):
        return min((unit*matrix[2] % level, unit*matrix[3] % level) for unit in signed)

    identity = (1, 0, 0, 1)
    representatives = {coset(identity): identity}
    queue = deque([identity])
    while queue:
        current = queue.popleft()
        for step in (inversion, translation):
            following = multiply(current, step)
            key = coset(following)
            if key not in representatives:
                representatives[key] = following
                queue.append(following)
    primitive = level*level
    for prime in prime_powers(level):
        primitive = primitive // (prime*prime) * (prime*prime-1)
    require(len(representatives)*len(signed) == primitive, 'primitive row coset index')
    elliptics = []
    for key, representative in representatives.items():
        for step, order in possible:
            following = multiply(representative, step)
            if coset(following) != key:
                continue
            lift = multiply(following, inverse(representative))
            top, side, lower, bottom = lift
            require(lower % level == 0 and top % level in signed, 'elliptic stabilizer')
            require(fold(top, level) != 1 and fold(pow(top, order, level), level) == 1,
                    'elliptic order upstairs')
            elliptics.append((top, side, eta_code((top, level*side, lower//level, bottom)), order))
    return elliptics


class RelativePicard:
    def __init__(self, level, supplied=None, mutation=None):
        require(level >= 5, 'unit lattice requires N >= 5')
        self.level, self.mutation = level, mutation
        self.moment = gcd(level, 2)*level
        self.group, self.generators = diamonds(level, supplied)
        self.lifts = {unit: unit if unit % 2 else unit+level for unit in self.group}
        require(all(gcd(lift, 2*level) == 1 for lift in self.lifts.values()), 'odd lifts')
        self.elliptics = elliptic_lifts(level, self.group)
        self.zero = (0, 0, 0)
        self.orbit_image = self.orbit_subgroup()
        self.cosets, self.representatives = self.quotient_cosets()
        self.accepted = set()
        self.before_inertia = set()
        self.evaluate()

    def plus(self, left, right):
        return ((left[0]+right[0]) % 12, (left[1]+right[1]) % self.moment, left[2] ^ right[2])

    def times(self, multiplier, record):
        return (multiplier*record[0] % 12, multiplier*record[1] % self.moment,
                record[2] if multiplier % 2 else 0)

    def floor_sign(self, unit, vector):
        if self.mutation == 'unsigned':
            return 0
        lift = self.lifts[unit]
        return sum((lift*label//self.level)*weight for label, weight in vector) % 2

    def mask(self, vector):
        return sum(self.floor_sign(unit, vector) << pos for pos, unit in enumerate(self.generators))

    def orbit_subgroup(self):
        records = set()
        for orbit in signed_orbits(self.level, self.group):
            records.add((len(orbit) % 12, sum(label*label for label in orbit) % self.moment,
                         self.mask(tuple((label, 1) for label in orbit))))
        subgroup, queue = {self.zero}, deque([self.zero])
        while queue:
            current = queue.popleft()
            for step in records:
                following = self.plus(current, step)
                if following not in subgroup:
                    subgroup.add(following)
                    queue.append(following)
        return subgroup

    def quotient_cosets(self):
        cosets, reps = {}, []
        for point in product(range(12), range(self.moment), range(1 << len(self.generators))):
            if point in cosets:
                continue
            reps.append(point)
            for element in self.orbit_image:
                target = self.plus(point, element)
                require(target not in cosets, 'disjoint orbit-image cosets')
                cosets[target] = point
        require(len(cosets) == 12*self.moment*(1 << len(self.generators)) and reps[0] == self.zero,
                'ambient group cardinality')
        return cosets, reps

    def lift_moments(self, total, square):
        if self.level == 5:
            second = (square-total)*pow(3, -1, 5) % 5
            vector = ((1, total-second), (2, second))
        else:
            gap = square - total
            vector = ((1, total-2*gap), (2, 3*gap), (3, -gap))
        require(sum(weight for _, weight in vector) == total and
                sum(label*label*weight for label, weight in vector) % self.moment == square,
                'integral moment representative')
        return vector

    def cocycle(self, vector, mask):
        signs = {1: 0}
        tree = deque([1])
        defects = {}
        for right in self.group:
            permuted = tuple((fold(right*label, self.level), weight) for label, weight in vector)
            for left in self.group:
                defects[left, right] = self.floor_sign(left, permuted) ^ self.floor_sign(left, vector)
        while tree:
            right = tree.popleft()
            for pos, left in enumerate(self.generators):
                following = fold(left*right, self.level)
                sign = ((mask >> pos) & 1) ^ signs[right] ^ defects[left, right]
                if following not in signs:
                    signs[following] = sign
                    tree.append(following)
                elif signs[following] != sign:
                    return None
        require(len(signs) == len(self.group), 'generator walk covers deck group')
        if any(signs[fold(left*right, self.level)] != signs[left] ^ signs[right] ^ defects[left, right]
               for left, right in product(self.group, repeat=2)):
            return None
        return signs

    def phases_trivial(self, vector, signs):
        if self.mutation == 'no-inertia':
            return True
        level = self.level
        for top, side, eta, _ in self.elliptics:
            numerator = sum(weight*(level*eta + 6*top*side*label*label - 6*level*side*label
                                    + 6*level*(top*label//level)) for label, weight in vector)
            if self.mutation == 'flat-elliptic-multiplier':
                numerator = 0
            if (numerator - 6*level*signs[fold(top, level)]) % (12*level):
                return False
        return True

    def evaluate(self):
        for point in self.representatives:
            total, square, decoration = point
            if any((unit*unit-1)*square % self.moment for unit in self.group):
                continue
            vector = self.lift_moments(total, square)
            signs = self.cocycle(vector, decoration ^ self.mask(vector))
            if signs is None:
                continue
            self.before_inertia.add(point)
            if self.phases_trivial(vector, signs):
                self.accepted.add(point)
        require(self.zero in self.accepted, 'trivial open class')
        require(all(self.times(len(self.group), point) in self.orbit_image for point in self.accepted),
                'degree annihilates open kernel')
        require(all(self.cosets[self.plus(left, right)] in self.accepted
                    for left, right in product(self.accepted, repeat=2)), 'closure of open kernel')

    def elementary_divisors(self):
        factors = []
        for prime, max_power in prime_powers(len(self.group)).items():
            sizes = [sum(self.times(prime**depth, point) in self.orbit_image for point in self.accepted)
                     for depth in range(max_power+1)]
            ranks = []
            for smaller, larger in zip(sizes, sizes[1:]):
                rank = 0
                while smaller < larger:
                    smaller *= prime
                    rank += 1
                require(smaller == larger, 'primary kernel sizes')
                ranks.append(rank)
            ranks.append(0)
            for depth, (old, new) in enumerate(zip(ranks, ranks[1:]), 1):
                require(old >= new, 'successive primary ranks')
                factors.extend([prime**depth]*(old-new))
        require(prod(factors) == len(self.accepted), 'elementary divisors give exact order')
        return factors

    def sign_character(self, values):
        require(len(values) == len(self.generators), 'one sign per generator')
        return self.cosets[(0, 0, sum(value << pos for pos, value in enumerate(values)))]


def show(label, answer):
    elliptic_counts = tuple(sum(order == chosen for *_, order in answer.elliptics) for chosen in (2, 3))
    print(f'{label}: deck={len(answer.group)} elliptic={elliptic_counts} '
          f'H1_units={len(answer.before_inertia)} quotient={answer.elementary_divisors() or [1]}')


def congruence_basis(size, constraints):
    basis = [[int(row == col) for col in range(size)] for row in range(size)]
    index = 1
    for modulus, weights in constraints:
        values = [sum(left*right for left, right in zip(row, weights)) for row in basis]
        for pos in range(1, size):
            while values[pos]:
                quotient = values[0]//values[pos]
                basis[0], basis[pos] = basis[pos], [left-quotient*right for left, right in zip(basis[0], basis[pos])]
                values[0], values[pos] = values[pos], values[0]-quotient*values[pos]
        factor = modulus//gcd(modulus, values[0])
        basis[0] = [factor*entry for entry in basis[0]]
        index *= factor
    require(all(sum(left*right for left, right in zip(row, weights)) % modulus == 0
                for row in basis for modulus, weights in constraints), 'invariant unit lattice constraints')
    return basis, index


def determinant(matrix):
    rows = [row[:] for row in matrix]
    require(rows and all(len(row) == len(rows) for row in rows), 'square cusp presentation')
    previous, sign = 1, 1
    for col in range(len(rows)-1):
        pivot_row = next((pos for pos in range(col, len(rows)) if rows[pos][col]), None)
        require(pivot_row is not None, 'cusp divisor rank')
        if pivot_row != col:
            rows[col], rows[pivot_row] = rows[pivot_row], rows[col]
            sign *= -1
        pivot = rows[col][col]
        for pos in range(col+1, len(rows)):
            for slot in range(col+1, len(rows)):
                dividend = pivot*rows[pos][slot] - rows[pos][col]*rows[col][slot]
                value, remainder = divmod(dividend, previous)
                require(not remainder, 'fraction-free determinant division')
                rows[pos][slot] = value
        previous = pivot
    return sign*rows[-1][-1]


def dyadic_factors(matrix, index):
    require(index > 0, 'nonzero cuspidal determinant')
    valuation = (index & -index).bit_length()-1
    modulus = 1 << (valuation+1)
    rows = [[value % modulus for value in row] for row in matrix]
    pivots = []
    while rows:
        choices = [(value & -value, pos, slot) for pos, row in enumerate(rows)
                   for slot, value in enumerate(row) if value]
        require(choices, 'dyadic modulus too short')
        factor, pos, slot = min(choices)
        rows[0], rows[pos] = rows[pos], rows[0]
        for row in rows:
            row[0], row[slot] = row[slot], row[0]
        unit = pow(rows[0][0]//factor, -1, modulus)
        pivot = [value*unit % modulus for value in rows[0]]
        require(pivot[0] == factor and all(value % factor == 0 for row in rows for value in row),
                'dyadic pivot divides the remaining matrix')
        rows = [[(value - (row[0]//factor)*ref) % modulus for value, ref in zip(row[1:], pivot[1:])]
                for row in rows[1:]]
        if factor != 1:
            pivots.append(factor)
    require(pivots == sorted(pivots) and prod(pivots) == 1 << valuation, 'dyadic determinant check')
    return pivots


def check_cusp_widths(level, signed, cusp_data):
    def bottom_coset(lower, bottom):
        return min((unit*lower % level, unit*bottom % level) for unit in signed)

    unseen = {bottom_coset(lower, bottom) for lower, bottom in product(range(level), repeat=2)
              if gcd(gcd(lower, bottom), level) == 1}
    require(len(unseen) == 2016, 'level-195 projective coset count')
    degrees = {}
    while unseen:
        first = min(unseen)
        lower, bottom = first
        divisor = gcd(lower, level)
        numerator = pow(bottom, -1, divisor) if divisor > 1 else 0
        label = (divisor, min(unit*numerator % divisor for unit in signed))
        degrees[label] = degrees.get(label, 0)+1
        current, width = first, 0
        while current in unseen:
            unseen.remove(current)
            current = bottom_coset(current[0], current[1]+current[0])
            width += 1
        require(current == first and width == level//divisor, 'cusp cycle and unramified width')
    require(degrees == {(divisor, first): degree for divisor, first, degree in cusp_data},
            'stable degrees versus cusp cycles')


def cusps_195(answer):
    level = answer.level
    require(level == 195 and len(answer.group) == 8, 'squarefree level-195 example only')
    signed = set(answer.group) | {level-unit for unit in answer.group}
    orbits = signed_orbits(level, answer.group)
    constraints = [(12, [len(orbit) for orbit in orbits]),
                   (level, [sum(label*label for label in orbit) for orbit in orbits])]
    for unit in answer.generators:
        constraints.append((2, [answer.floor_sign(unit, tuple((label, 1) for label in orbit)) for orbit in orbits]))
    basis, index = congruence_basis(len(orbits), constraints)
    require(index == abs(determinant(basis)) == len(answer.orbit_image), 'invariant orbit-lattice index')
    cusp_data = []
    for divisor in range(1, level+1):
        if level % divisor:
            continue
        image = {unit % divisor for unit in signed}
        remaining = {unit for unit in range(divisor) if gcd(unit, divisor) == 1}
        complementary = sum(gcd(unit, level//divisor) == 1 for unit in range(level//divisor))
        degree, remainder = divmod(len(image)*complementary, len(signed))
        require(degree > 0 and not remainder, 'squarefree cusp degree')
        while remaining:
            first = min(remaining)
            orbit = {(unit*first) % divisor for unit in image}
            require(orbit <= remaining and len(orbit) == len(image), 'stable cusp orbit')
            remaining -= orbit
            cusp_data.append((divisor, first, 1 if answer.mutation == 'rational-cusps-only' else degree))
    check_cusp_widths(level, signed, cusp_data)
    require(sum(degree for _, _, degree in cusp_data) == 48 and len(cusp_data) == len(orbits)+1,
            'geometric cusp count and rational divisor rank')
    omit = cusp_data.index((level, 1, 1))
    matrix = []
    for row in basis:
        orders = []
        for divisor, first, _ in cusp_data:
            numerator = 0
            for weight, orbit in zip(row, orbits):
                for label in orbit:
                    residue = first*label % divisor
                    numerator += weight*(6*residue*residue-6*divisor*residue+divisor*divisor)
            order, remainder = divmod(numerator, 12*divisor)
            require(not remainder, 'integral Bernoulli order at a cusp')
            orders.append(order)
        require(sum(order*entry[2] for order, entry in zip(orders, cusp_data)) == 0, 'weighted degree zero')
        matrix.append(orders[:omit]+orders[omit+1:])
    determinant_abs = abs(determinant(matrix))
    factors = dyadic_factors(matrix, determinant_abs)
    print(f'195 stable cusp orbits={len(cusp_data)} invariant unit index={index} '
          f'cuspidal order={determinant_abs} cuspidal 2-part={factors}; torsion 2-part={sorted([2]+factors)}')
    return factors


def small_subgroups():
    pairs = 0
    for level in range(5, 41):
        full, _ = diamonds(level, None)
        subgroups = {(1,): ()}
        queue = deque([(1,)])
        while queue:
            group = queue.popleft()
            for unit in full:
                if unit in group:
                    continue
                newer, basis = diamonds(level, subgroups[group]+(unit,))
                if newer not in subgroups:
                    subgroups[newer] = basis
                    queue.append(newer)
        for group, basis in subgroups.items():
            if group in ((1,), full):
                continue
            result = RelativePicard(level, basis)
            require(not result.elementary_divisors(), f'proper group with nontrivial quotient: {level},{basis}')
            pairs += 1
    print(f'all {pairs} strictly intermediate groups at 5 <= N <= 40: quotient=[1]')
    return pairs


def small_endpoint(level, supplied=None):
    require(1 <= level <= 4, 'small identity endpoint')
    require(all(gcd(unit, level) == 1 for unit in (supplied or ())), 'nonunit at a small level')
    require({unit for unit in range(level) if gcd(unit, level) == 1} == {1 % level, -1 % level},
            'small diamond quotient is trivial')
    print(f'{level} full: identity cover; quotient=[1]')


def standard(mutation=None):
    require(eta_code((0, -1, 1, 0)) == 9 and eta_code((0, -1, 1, 1)) == 10, 'elliptic eta convention')
    example = RelativePicard(195, (187, 181), mutation)
    require(len(example.group) == 8 and not example.elliptics, 'level 195 deck and inertia')
    first = example.sign_character((0, 1))
    other = example.sign_character((1, 0))
    require(first != example.zero and first in example.accepted and other == example.zero,
            'level 195 two package signs')
    require(example.elementary_divisors() == [2], 'level 195 full relative group')
    require(len({item[:2] for item in example.orbit_image}) == 36 and
            {record[2] for record in example.orbit_image if record[:2] == (0, 0)} == {0, 1},
            'level 195 orbit moments and invariant signs')
    show('195 <187,181>', example)
    require(cusps_195(example) == [2, 4, 4, 8, 16, 16, 16, 16, 16, 32, 32], 'level 195 cuspidal 2-part')
    cubic = RelativePicard(133, (23,), mutation)
    require(cubic.elementary_divisors() == [3], 'order-three example')
    show('133 <23>', cubic)
    for level in range(1, 5):
        small_endpoint(level)
    for level in range(5, 61):
        endpoint = RelativePicard(level, mutation=mutation)
        require(not endpoint.elementary_divisors(), f'full endpoint N={level}')
        show(f'{level} full', endpoint)
    for level, generators in [(13, (5,)), (17, (4,)), (21, (8,)), (25, (7,)), (35, (6,)),
                              (33, (2,)), (33, (10,)), (39, (4,)), (39, (5,)), (39, (14,))]:
        result = RelativePicard(level, generators, mutation)
        require(1 < len(result.group) < len(diamonds(level, None)[0]), 'proper intermediate group')
        require(not result.elementary_divisors(), f'intermediate N={level}')
        show(f'{level} <{generators[0]}>', result)
    require(small_subgroups() == 52, 'all proper small subgroups')


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_mutually_exclusive_group()
    commands.add_argument('--controls', action='store_true')
    commands.add_argument('--mutate', choices=('unsigned', 'no-inertia', 'flat-elliptic-multiplier', 'rational-cusps-only'))
    commands.add_argument('--level', type=int)
    parser.add_argument('--generators', nargs='*', type=int)
    arguments = parser.parse_args()
    if arguments.generators is not None and arguments.level is None:
        parser.error('--generators needs --level')
    if arguments.controls:
        for mutation, reason in [('unsigned', 'level 195 two package signs'), ('no-inertia', 'full endpoint N=5'),
                                 ('flat-elliptic-multiplier', 'full endpoint N=7'),
                                 ('rational-cusps-only', 'stable degrees versus cusp cycles')]:
            try:
                with redirect_stdout(StringIO()):
                    standard(mutation)
            except ValueError as error:
                require(str(error) == reason, f'{mutation} rejected for wrong reason: {error}')
                print(f'REJECT {mutation}: {reason}')
            else:
                raise ValueError(f'accepted mutation {mutation}')
    elif arguments.level is not None:
        if arguments.level <= 4:
            small_endpoint(arguments.level, arguments.generators)
        else:
            show(str(arguments.level), RelativePicard(arguments.level, arguments.generators))
    else:
        standard(arguments.mutate)


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        print(f'CONTROLLED REFUSAL: {error}')
        raise SystemExit(1)
    except OSError:
        print('CONTROLLED REFUSAL: unreadable checker input')
        raise SystemExit(1)
