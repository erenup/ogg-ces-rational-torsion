"""Integral presentation and branch-divisor test for five pure-sign covers."""

import argparse
from functools import cache
from math import gcd, lcm, prod


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def exact(number, divisor, reason):
    quotient, remainder = divmod(number, divisor)
    need(not remainder, reason)
    return quotient


@cache
def units(modulus):
    return tuple(value for value in range(modulus) if gcd(value, modulus) == 1)


@cache
def divisors(level):
    return tuple(value for value in range(1, level + 1) if level % value == 0)


def fold(value, modulus):
    return min(value % modulus, -value % modulus)


def signs(level):
    return frozenset((1 % level, -1 % level))


def adjoin(level, subgroup, unit):
    need(gcd(unit, level) == 1, 'nonunit subgroup generator')
    result = set(subgroup)
    power = unit % level
    while power not in subgroup:
        result.update(power * value % level for value in subgroup)
        power = power * unit % level
    return frozenset(result)


def generated(level, generators):
    subgroup = signs(level)
    for unit in generators:
        subgroup = adjoin(level, subgroup, unit)
    return subgroup


def subgroups(level):
    base = signs(level)
    discovered, queue = {base: ()}, [base]
    candidates = sorted({fold(unit, level) for unit in units(level)})
    for subgroup in queue:
        for unit in candidates:
            if unit in subgroup:
                continue
            enlarged = adjoin(level, subgroup, unit)
            if enlarged not in discovered:
                discovered[enlarged] = (*discovered[subgroup], unit)
                queue.append(enlarged)
    return sorted(discovered.items(), key=lambda item: tuple(sorted(item[0])))


def bezout(first, second):
    older, newer, left, next_left = first, second, 1, 0
    while newer:
        quotient, remainder = divmod(older, newer)
        older, newer = newer, remainder
        left, next_left = next_left, left - quotient * next_left
    return older, left, (older - left * first) // second


def dot(first, second):
    return sum(left * right for left, right in zip(first, second) if left and right)


def congruence_lattice(rank, constraints):
    basis = [[int(row == column) for column in range(rank)] for row in range(rank)]
    for weights, modulus in constraints:
        residues = [dot(row, weights) % modulus for row in basis]
        if not any(residues):
            continue
        pivot = min((index for index in range(rank) if residues[index]), key=residues.__getitem__)
        common = residues[pivot]
        for index, lower in enumerate(residues):
            if index == pivot or not lower:
                continue
            if lower % common == 0:
                multiple = lower // common
                basis[index] = [entry - multiple * head for head, entry in zip(basis[pivot], basis[index])]
            else:
                divisor, left, right = bezout(common, lower)
                head, tail = basis[pivot], basis[index]
                basis[pivot] = [left * top + right * bottom for top, bottom in zip(head, tail)]
                basis[index] = [(common // divisor) * bottom - (lower // divisor) * top for top, bottom in zip(head, tail)]
                common = divisor
        multiple = modulus // gcd(modulus, common)
        basis[pivot] = [multiple * entry for entry in basis[pivot]]
    need(all(dot(row, weights) % modulus == 0 for weights, modulus in constraints for row in basis),
         'basis violates a unit congruence')
    return basis


def determinant(matrix):
    if not matrix:
        return 1
    work, scale, previous = [row[:] for row in matrix], 1, 1
    for row in work:
        content = gcd(*row)
        if not content:
            return 0
        if content > 1:
            scale *= content
            row[:] = [value // content for value in row]
    for index in range(len(work) - 1):
        position = next((pos for pos in range(index, len(work)) if work[pos][index]), None)
        if position is None:
            return 0
        if position != index:
            work[position], work[index] = work[index], work[position]
            scale = -scale
        head = work[index][index + 1:]
        lead = work[index][index]
        for row in work[index + 1:]:
            lower = row[index]
            row[index + 1:] = [exact(lead * bottom - lower * top, previous, 'nonexact Bareiss division')
                               for top, bottom in zip(head, row[index + 1:])]
        previous = lead
    return scale * work[-1][-1]


def invariant_factors(cyclic):
    result = []
    for value in cyclic:
        need(value > 0, 'nonpositive cyclic order')
        if value == 1:
            continue
        for index, prior in enumerate(result):
            result[index], value = gcd(prior, value), lcm(prior, value)
        result.append(value)
    result = tuple(value for value in result if value > 1)
    need(all(right % left == 0 for left, right in zip(result, result[1:])), 'not invariant factors')
    return result


def smith(matrix):
    size = len(matrix)
    need(all(len(row) == size for row in matrix), 'nonsquare cusp presentation')
    order = abs(determinant(matrix))
    need(order > 0, 'singular cusp presentation')
    if order == 1:
        return ()
    work = [[value % order for value in row] for row in matrix]
    cyclic = []
    for index in range(size):
        choice = next(((row, col) for row in range(index, size) for col in range(index, size)
                       if work[row][col]), None)
        if choice is None:
            cyclic.extend([order] * (size - index))
            break
        row, col = choice
        work[index], work[row] = work[row], work[index]
        if col != index:
            for row in work[index:]:
                row[index], row[col] = row[col], row[index]
        head = work[index]
        value = head[index]
        pivot = gcd(value, order)
        reduced = order // pivot
        unit = pow(value // pivot, -1, reduced)
        coprime = pivot
        while (common := gcd(coprime, reduced)) > 1:
            coprime //= common
        if coprime > 1:
            unit += reduced * ((1 - unit) * pow(reduced, -1, coprime) % coprime)
        need(gcd(unit, order) == 1 and value * unit % order == pivot, 'Smith row scaling')
        head[index:] = [entry * unit % order for entry in head[index:]]
        while True:
            for other in work[index + 1:]:
                lower = other[index]
                if not lower:
                    continue
                quotient, remainder = divmod(lower, pivot)
                if not remainder:
                    other[index:] = [(bottom - quotient * top) % order for top, bottom in zip(head[index:], other[index:])]
                else:
                    common, left, right = bezout(pivot, lower)
                    upper, bottom = head[index:], other[index:]
                    head[index:] = [(left * top + right * tail) % order for top, tail in zip(upper, bottom)]
                    other[index:] = [((pivot // common) * tail - (lower // common) * top) % order for top, tail in zip(upper, bottom)]
                    pivot = common
            col = next((col for col in range(index + 1, size) if head[col] % pivot), None)
            if col is None:
                break
            side = head[col]
            common, left, right = bezout(pivot, side)
            for other in work[index:]:
                top, tail = other[index], other[col]
                other[index] = (left * top + right * tail) % order
                other[col] = ((pivot // common) * tail - (side // common) * top) % order
            pivot = common
        need(head[index] == pivot and all(other[index] == 0 for other in work[index + 1:]), 'Smith pivot not isolated')
        cyclic.append(pivot)
    factors = invariant_factors(cyclic)
    need(prod(factors) == order, 'Smith factors disagree with determinant')
    return factors


def cusp_orbits(level, subgroup, mutation):
    orbits = []
    for divisor in divisors(level):
        cofactor = level // divisor
        tops = {unit % divisor for unit in subgroup}
        inertia = sum((unit - 1) % lcm(divisor, cofactor) == 0 for unit in subgroup)
        kernel = exact(len(subgroup), len(tops), 'diamond image size')
        degree = exact(len(units(cofactor)) * inertia, kernel, 'nonintegral orbit degree')
        width = exact(cofactor, inertia, 'nonintegral cusp width') if mutation != 'width' else cofactor
        parabolic = next(step for step in divisors(cofactor) if divisor**2 * step % level == 0
                         and (1 + divisor * step) % level in subgroup)
        need(width == parabolic, 'cusp width disagrees with parabolic stabilizer')
        unseen = set(units(divisor))
        while unseen:
            top = min(unseen)
            unseen.difference_update(top * value % divisor for value in tops)
            orbits.append((divisor, top, degree, width))
    orbits.sort(key=lambda orbit: orbit[:2] != (level, 1))
    need(orbits[0] == (level, 1, 1, 1), 'rational reference cusp')
    jordan = level * len(units(level))
    for prime in divisors(level):
        if prime > 1 and len(divisors(prime)) == 2:
            jordan = exact(jordan * (prime + 1), prime, 'primitive column count')
    need(sum(degree * width for _, _, degree, width in orbits) * len(subgroup) == jordan, 'cusp widths do not exhaust cosets')
    return orbits


def cusp_group(level, subgroup, generators, mutation=None):
    need(generated(level, generators) == subgroup, 'generators disagree with residue key')
    if level <= 4:
        need(subgroup == frozenset(units(level)), 'nontrivial small diamond')
        count = (1, 2, 2, 3)[level - 1]
        return (), count, count
    orbits = cusp_orbits(level, subgroup, mutation)
    labels = set(range(1, level // 2 + 1))
    columns = []
    while labels:
        label = min(labels)
        orbit = tuple(sorted({fold(unit * label, level) for unit in subgroup}))
        labels.difference_update(orbit)
        columns.append(orbit)
    rank = len(columns)
    need(rank + 1 == len(orbits), 'unit rank versus stable boundary rank')
    constraints = [([len(orbit) for orbit in columns], 12),
                   ([sum(label**2 for label in orbit) for orbit in columns], level * gcd(level, 2))]
    if mutation != 'sign':
        for generator in generators:
            lift = generator if generator % 2 else generator + level
            need(gcd(lift, 2 * level) == 1, 'noninvertible odd diamond lift')
            constraints.append(([sum(lift * label // level for label in orbit) for orbit in columns], 2))
    basis = congruence_lattice(rank, constraints)
    support = [[(index, weight) for index, weight in enumerate(row) if weight] for row in basis]
    relations = []
    for divisor, top, _, width in orbits:
        def numerator(label):
            residue = top * label % divisor
            return width * (divisor**2 + 6 * residue * (residue - divisor))
        raw = [sum(numerator(label) for label in column) for column in columns]
        relations.append([exact(sum(weight * raw[index] for index, weight in row), 12 * level, 'nonintegral unit valuation')
                          for row in support])
    degrees = [orbit[2] for orbit in orbits]
    need(all(dot(degrees, column) == 0 for column in zip(*relations)), 'unit divisor has nonzero degree')
    return smith(relations[1:]), sum(degrees), len(orbits)


CASES = (
    {
        'level': 80,
        'generators': (3, 13),
        'character_bits': (1, 0),
        'support': (2, 3, 5, 6, 8, 9, 10),
        'split': False,
    },
    {
        'level': 160,
        'generators': (7, 31),
        'character_bits': (0, 1),
        'support': (2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18),
        'split': False,
    },
    {
        'level': 160,
        'generators': (3, 13),
        'character_bits': (1, 0),
        'support': (3, 5, 8, 10, 11),
        'split': True,
    },
    {
        'level': 195,
        'generators': (2, 7),
        'character_bits': (1, 0),
        'support': (),
        'split': True,
    },
    {
        'level': 195,
        'generators': (8, 14),
        'character_bits': (0, 1),
        'support': (),
        'split': True,
    },
)


def case_label(case):
    return f"{case['level']};{','.join(map(str, case['generators']))}"


def cusp_columns(level, subgroup):
    labels = set(range(1, level // 2 + 1))
    columns = []
    while labels:
        label = min(labels)
        orbit = tuple(sorted({fold(unit * label, level) for unit in subgroup}))
        labels.difference_update(orbit)
        columns.append(orbit)
    return tuple(columns)


def character_values(level, subgroup, generators, bits):
    need(len(generators) == len(bits), 'character bit count')
    values = {1 % level: 0}
    queue = [1 % level]
    while queue:
        current = queue.pop()
        for position, generator in enumerate(generators):
            target_value = values[current] ^ bits[position]
            for target in (current * generator % level, current * (-generator) % level):
                if target not in values:
                    values[target] = target_value
                    queue.append(target)
                else:
                    need(values[target] == target_value, 'inconsistent sign character')
    need(set(values) == set(subgroup), 'character does not cover the deck group')
    need(values.get((-1) % level) == 0, 'character is nontrivial on the scalar')
    return values


def branch_support(level, subgroup, orbits, character):
    support = []
    for position, (divisor, top, degree, width) in enumerate(orbits[1:], 1):
        modulus = lcm(divisor, level // divisor)
        stabilizer = [unit for unit in subgroup if (unit - 1) % modulus == 0]
        need(stabilizer, 'cusp stabilizer is empty')
        if any(character[unit] for unit in stabilizer):
            support.append(position)
    return tuple(support)


def presentation(level, subgroup, generators, orbits, columns, mutation=''):
    constraints = [([len(orbit) for orbit in columns], 12),
                   ([sum(label ** 2 for label in orbit) for orbit in columns], level * gcd(level, 2))]
    for generator in generators:
        lift = generator if generator % 2 else generator + level
        need(gcd(lift, 2 * level) == 1, 'noninvertible odd diamond lift')
        constraints.append(([sum(lift * label // level for label in orbit) for orbit in columns], 2))
    basis = congruence_lattice(len(columns), constraints)
    support = [[(index, weight) for index, weight in enumerate(row) if weight] for row in basis]
    relations = []
    for divisor, top, _, width in orbits:
        def numerator(label):
            residue = top * label % divisor
            return width * (divisor ** 2 + 6 * residue * (residue - divisor))

        raw = [sum(numerator(label) for label in column) for column in columns]
        relations.append([exact(sum(weight * raw[index] for index, weight in row),
                                12 * level, 'nonintegral unit valuation')
                          for row in support])
    degrees = [orbit[2] for orbit in orbits]
    if mutation == 'presentation':
        relations[1][0] += 1
    need(all(dot(degrees, column) == 0 for column in zip(*relations)), 'unit divisor has nonzero degree')
    matrix = relations[1:]
    need(len(matrix) == len(columns) and all(len(row) == len(columns) for row in matrix),
         'degree-zero presentation is not square')
    return matrix


def xor_rank(rows, width):
    pivots = {}
    for row in rows:
        bits = sum((value & 1) << index for index, value in enumerate(row))
        while bits:
            pivot = bits.bit_length() - 1
            if pivot in pivots:
                bits ^= pivots[pivot]
            else:
                pivots[pivot] = bits
                break
    need(all(0 <= pivot < width for pivot in pivots), 'binary pivot outside presentation')
    return len(pivots)


def divisible_by_two(matrix, divisor):
    size = len(matrix)
    need(len(divisor) == size and all(len(row) == size for row in matrix),
         'binary divisor dimension')
    principal_columns = [[matrix[row][column] for row in range(size)] for column in range(size)]
    original_rank = xor_rank(principal_columns, size)
    enlarged_rank = xor_rank(principal_columns + [divisor], size)
    return original_rank == enlarged_rank


def run_case(case, mutation=''):
    level = case['level']
    generators = case['generators']
    subgroup = generated(level, generators)
    need(generated(level, generators) == subgroup, 'generator closure')
    orbits = cusp_orbits(level, subgroup, mutation)
    columns = cusp_columns(level, subgroup)
    need(len(columns) + 1 == len(orbits), 'cusp-coordinate rank')
    character = character_values(level, subgroup, generators, case['character_bits'])
    kernel = frozenset(unit for unit in subgroup if not character[unit])
    upstairs = cusp_orbits(level, kernel, '')
    tested = dict.fromkeys(character, 0) if mutation == 'support' else character
    actual_support = branch_support(level, subgroup, orbits, tested)
    branch_degree = sum(orbits[position][2] for position in actual_support)
    if mutation == 'degree':
        branch_degree = len(actual_support)
    need(branch_degree == 2 * sum(row[2] for row in orbits) - sum(row[2] for row in upstairs),
         'branch degree versus covering fibres')
    need(actual_support == case['support'], 'branch support mismatch')
    matrix = presentation(level, subgroup, generators, orbits, columns, mutation)

    divisor = [0] * len(columns)
    for position in actual_support:
        divisor[position - 1] = 1
    oriented_divisor = [-value for value in divisor]
    split = divisible_by_two(matrix, oriented_divisor)
    need(split == case['split'], 'unexpected splitting decision')
    factors = smith(matrix)
    support_text = ','.join(map(str, actual_support)) or '-'
    factor_text = ','.join(map(str, factors)) or '1'
    print(f"{case_label(case)}\tdegree={branch_degree}\tsupport={support_text}\t"
          f"C={factor_text}\tsplit={'yes' if split else 'no'}")
    return split


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controls', action='store_true')
    parser.add_argument('--mutate', choices=('support', 'width', 'degree', 'presentation'))
    arguments = parser.parse_args()
    need(not (arguments.controls and arguments.mutate), 'controls and mutation are exclusive')
    if arguments.controls:
        controls = (
            ('support', 'branch degree versus covering fibres'),
            ('width', 'cusp width disagrees with parabolic stabilizer'),
            ('degree', 'branch degree versus covering fibres'),
            ('presentation', 'unit divisor has nonzero degree'),
        )
        for mutation, reason in controls:
            try:
                for case in CASES:
                    run_case(case, mutation)
            except ValueError as error:
                need(str(error) == reason, f'{mutation} rejected for wrong reason: {error}')
                print(f'REJECT {mutation}: {reason}')
            else:
                raise ValueError(f'accepted mutation {mutation}')
    elif arguments.mutate:
        for case in CASES:
            run_case(case, arguments.mutate)
    else:
        for case in CASES:
            run_case(case)


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        print(f'CONTROLLED REFUSAL: {error}')
        raise SystemExit(1)
    except OSError:
        print('CONTROLLED REFUSAL: unreadable checker input')
        raise SystemExit(1)
