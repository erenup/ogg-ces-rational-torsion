"""Five pure-sign branch matrices and two level-160 certificates, using the model of branch_presentation.py."""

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
    need(gcd(unit, level) == 1, "nonunit subgroup generator")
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


def bezout(first, second):
    older, newer, left, next_left = first, second, 1, 0
    while newer:
        quotient, remainder = divmod(older, newer)
        older, newer = newer, remainder
        left, next_left = next_left, left - quotient * next_left
    return older, left, (older - left * first) // second


def dot(first, second):
    return sum(left * right for left, right in zip(first, second))


def determinant(matrix):
    if not matrix:
        return 1
    work, scale, previous = [list(row) for row in matrix], 1, 1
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
            row[index + 1:] = [exact(lead * bottom - lower * top, previous,
                                      "nonexact Bareiss division")
                               for top, bottom in zip(head, row[index + 1:])]
        previous = lead
    return scale * work[-1][-1]


def invariant_factors(cyclic):
    result = []
    for value in cyclic:
        need(value > 0, "nonpositive cyclic order")
        if value == 1:
            continue
        for index, prior in enumerate(result):
            result[index], value = gcd(prior, value), lcm(prior, value)
        result.append(value)
    result = tuple(value for value in result if value > 1)
    need(all(right % left == 0 for left, right in zip(result, result[1:])),
         "not invariant factors")
    return result


def smith(matrix):
    size = len(matrix)
    need(size and all(len(row) == size for row in matrix), "nonsquare presentation")
    order = abs(determinant(matrix))
    need(order > 0, "singular presentation")
    if order == 1:
        return ()
    work = [[value % order for value in row] for row in matrix]
    cyclic = []
    for index in range(size):
        choice = next(((row, col) for row in range(index, size)
                       for col in range(index, size) if work[row][col]), None)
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
        need(gcd(unit, order) == 1 and value * unit % order == pivot,
             "Smith row scaling")
        head[index:] = [entry * unit % order for entry in head[index:]]
        while True:
            for other in work[index + 1:]:
                lower = other[index]
                if not lower:
                    continue
                quotient, remainder = divmod(lower, pivot)
                if not remainder:
                    other[index:] = [(bottom - quotient * top) % order
                                     for top, bottom in zip(head[index:], other[index:])]
                else:
                    common, left, right = bezout(pivot, lower)
                    upper, bottom = head[index:], other[index:]
                    head[index:] = [(left * top + right * tail) % order
                                    for top, tail in zip(upper, bottom)]
                    other[index:] = [((pivot // common) * tail -
                                      (lower // common) * top) % order
                                     for top, tail in zip(upper, bottom)]
                    pivot = common
            col = next((col for col in range(index + 1, size)
                        if head[col] % pivot), None)
            if col is None:
                break
            side = head[col]
            common, left, right = bezout(pivot, side)
            for other in work[index:]:
                top, tail = other[index], other[col]
                other[index] = (left * top + right * tail) % order
                other[col] = ((pivot // common) * tail -
                              (side // common) * top) % order
            pivot = common
        need(head[index] == pivot and
             all(other[index] == 0 for other in work[index + 1:]),
             "Smith pivot not isolated")
        cyclic.append(pivot)
    factors = invariant_factors(cyclic)
    need(prod(factors) == order, "Smith factors disagree with determinant")
    return factors


def congruence_lattice(rank, constraints):
    basis = [[int(row == column) for column in range(rank)] for row in range(rank)]
    index = 1
    for weights, modulus in constraints:
        residues = [dot(row, weights) % modulus for row in basis]
        common_index = modulus
        for residue in residues:
            common_index = gcd(common_index, residue)
        index *= modulus // common_index
        if not any(residues):
            continue
        pivot = min((position for position in range(rank) if residues[position]),
                    key=residues.__getitem__)
        common = residues[pivot]
        for position, lower in enumerate(residues):
            if position == pivot or not lower:
                continue
            if lower % common == 0:
                multiple = lower // common
                basis[position] = [entry - multiple * head
                                    for head, entry in zip(basis[pivot], basis[position])]
            else:
                divisor, left, right = bezout(common, lower)
                head, tail = basis[pivot], basis[position]
                basis[pivot] = [left * top + right * bottom
                                for top, bottom in zip(head, tail)]
                basis[position] = [(common // divisor) * bottom -
                                   (lower // divisor) * top
                                   for top, bottom in zip(head, tail)]
                common = divisor
        multiple = modulus // gcd(modulus, common)
        basis[pivot] = [multiple * entry for entry in basis[pivot]]
    need(all(dot(row, weights) % modulus == 0
             for weights, modulus in constraints for row in basis),
         "unit basis violates a congruence")
    need(abs(determinant(basis)) == index, "unit basis is not the full congruence lattice")
    return tuple(tuple(row) for row in basis), index


def cusp_orbits(level, subgroup):
    orbits = []
    for divisor in divisors(level):
        cofactor = level // divisor
        tops = {unit % divisor for unit in subgroup}
        inertia = sum((unit - 1) % lcm(divisor, cofactor) == 0
                      for unit in subgroup)
        kernel = exact(len(subgroup), len(tops), "diamond image size")
        degree = exact(len(units(cofactor)) * inertia, kernel,
                       "nonintegral orbit degree")
        width = exact(cofactor, inertia, "nonintegral cusp width")
        parabolic = next(step for step in divisors(cofactor)
                         if divisor ** 2 * step % level == 0 and
                         (1 + divisor * step) % level in subgroup)
        need(width == parabolic, "cusp width disagrees with parabolic stabilizer")
        unseen = set(units(divisor))
        while unseen:
            top = min(unseen)
            unseen.difference_update(top * value % divisor for value in tops)
            orbits.append((divisor, top, degree, width))
    orbits.sort(key=lambda orbit: orbit[:2] != (level, 1))
    need(orbits[0] == (level, 1, 1, 1), "rational reference cusp")
    return tuple(orbits)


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
    values = {1 % level: 0}
    queue = [1 % level]
    while queue:
        current = queue.pop()
        for position, generator in enumerate(generators):
            target_value = values[current] ^ bits[position]
            for target in (current * generator % level,
                           current * (-generator) % level):
                if target not in values:
                    values[target] = target_value
                    queue.append(target)
                else:
                    need(values[target] == target_value,
                         "inconsistent sign character")
    need(set(values) == set(subgroup), "character does not cover the deck group")
    need(values.get((-1) % level) == 0, "character is nontrivial on the scalar")
    return values


def branch_support(level, subgroup, orbits, character):
    support = []
    for position, (divisor, _, _, _) in enumerate(orbits[1:], 1):
        modulus = lcm(divisor, level // divisor)
        stabilizer = [unit for unit in subgroup if (unit - 1) % modulus == 0]
        need(stabilizer, "cusp stabilizer is empty")
        if any(character[unit] for unit in stabilizer):
            support.append(position)
    return tuple(support)


def unit_constraints(level, generators, columns):
    constraints = [([len(column) for column in columns], 12),
                   ([sum(label * label for label in column) for column in columns],
                    level * gcd(level, 2))]
    for generator in generators:
        lift = generator if generator % 2 else generator + level
        need(gcd(lift, 2 * level) == 1, "noninvertible odd diamond lift")
        constraints.append(([sum(lift * label // level for label in column)
                             for column in columns], 2))
    return tuple((tuple(weights), modulus) for weights, modulus in constraints)


def presentation(level, subgroup, generators, orbits, columns, mode):
    constraints = unit_constraints(level, generators, columns)
    basis, index = congruence_lattice(len(columns), constraints)
    relations = []
    for divisor, top, _, width in orbits:
        raw = []
        if mode == "optimized":
            raw = [sum(width * (divisor * divisor +
                                 6 * (top * label % divisor) *
                                 ((top * label % divisor) - divisor))
                        for label in column) for column in columns]
        else:
            for column in columns:
                total = 0
                for label in column:
                    residue = top * label % divisor
                    total += width * (divisor * divisor +
                                      6 * residue * (residue - divisor))
                raw.append(total)
        relations.append([exact(sum(weight * raw[position]
                                   for position, weight in enumerate(row)),
                                12 * level, "nonintegral unit valuation")
                          for row in basis])
    degrees = [orbit[2] for orbit in orbits]
    need(all(dot(degrees, column) == 0 for column in zip(*relations)),
         "unit divisor has nonzero degree")
    matrix = tuple(tuple(row) for row in relations[1:])
    need(len(matrix) == len(columns) and
         all(len(row) == len(columns) for row in matrix),
         "degree-zero presentation is not square")
    return matrix, basis, index


def rank_mod_two(rows, width):
    pivots = {}
    for row in rows:
        bits = sum((value & 1) << position for position, value in enumerate(row))
        while bits:
            pivot = bits.bit_length() - 1
            if pivot in pivots:
                bits ^= pivots[pivot]
            else:
                pivots[pivot] = bits
                break
    need(all(0 <= pivot < width for pivot in pivots), "binary pivot outside presentation")
    return len(pivots)


def divisible_by_two(matrix, divisor):
    size = len(matrix)
    columns = [[matrix[row][column] for row in range(size)]
               for column in range(size)]
    return rank_mod_two(columns, size) == rank_mod_two(columns + [divisor], size)


def augmented(matrix, divisor):
    return tuple(tuple([*row, divisor[position]]) for position, row in enumerate(matrix)) + \
        (tuple([0] * len(matrix) + [2]),)


def primary(factors, prime):
    result = []
    for value in factors:
        part = 1
        while value % prime == 0:
            part *= prime
            value //= prime
        if part > 1:
            result.append(part)
    return tuple(result)


def mat_vec(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def case_label(case):
    return f"{case['level']};{','.join(map(str, case['generators']))}"


CASES = (
    {
        "level": 80,
        "generators": (3, 13),
        "bits": (1, 0),
        "support": (2, 3, 5, 6, 8, 9, 10),
        "C": (24, 168, 168),
        "T": (24, 168, 336),
        "split": False,
    },
    {
        "level": 160,
        "generators": (7, 31),
        "bits": (0, 1),
        "support": (2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18),
        "C": (2, 2, 2, 4, 4, 48, 624, 420576, 420576),
        "T": (2, 2, 4, 4, 4, 48, 624, 420576, 420576),
        "split": False,
    },
    {
        "level": 160,
        "generators": (3, 13),
        "bits": (1, 0),
        "support": (3, 5, 8, 10, 11),
        "C": (2, 2, 24, 336, 336, 336),
        "T": (2, 2, 2, 24, 336, 336, 336),
        "split": True,
    },
    {
        "level": 195,
        "generators": (2, 7),
        "bits": (1, 0),
        "support": (),
        "C": (2, 4, 4, 8, 112, 672, 3360),
        "T": (2, 2, 4, 4, 8, 112, 672, 3360),
        "split": True,
    },
    {
        "level": 195,
        "generators": (8, 14),
        "bits": (0, 1),
        "support": (),
        "C": (2, 4, 4, 8, 16, 16, 336, 336, 336, 323232, 117979680),
        "T": (2, 2, 4, 4, 8, 16, 16, 336, 336, 336, 323232, 117979680),
        "split": True,
    },
)


SPLIT_D = (0, 0, 0, 1, 0, 1, -1, -1, -1, 0, 0, 3, 3, 3)
SPLIT_Z = (0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0)
SPLIT_RAW = (0, 0, 0, 0, 0, 0, -2, 0, 1, 1, 0, 1, 2, 0)
NONSPLIT_F = (0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0)


def run_case(case, mode, mutation=None):
    level = case["level"]
    generators = case["generators"]
    subgroup = generated(level, generators)
    orbits = cusp_orbits(level, subgroup)
    columns = cusp_columns(level, subgroup)
    need(len(orbits) == len(columns) + 1, "stable cusp rank")
    character = character_values(level, subgroup, generators, case["bits"])
    support = branch_support(level, subgroup, orbits, character)
    need(support == case["support"], "branch support mismatch")
    matrix, basis, lattice_index = presentation(level, subgroup, generators,
                                                 orbits, columns, mode)
    divisor = [0] * len(columns)
    for position in support:
        divisor[position - 1] = 1
    if mutation == "matrix":
        matrix = tuple(tuple(value + (1 if row == 0 and column == 0 else 0)
                             for column, value in enumerate(values))
                       for row, values in enumerate(matrix))
    if mutation == "divisor":
        divisor[0] ^= 1
    if mutation == "functional":
        functional = list(NONSPLIT_F)
        functional[3] ^= 1
    else:
        functional = list(NONSPLIT_F)
    factors = smith(matrix)
    need(factors == case["C"], "cuspidal Smith factors")
    extension_factors = smith(augmented(matrix, divisor))
    need(extension_factors == case["T"], "extension Smith factors")
    split = divisible_by_two(matrix, divisor)
    need(split == case["split"], "two-divisibility decision")
    if case["split"] and level == 160 and generators == (3, 13):
        need(tuple(divisor) == (0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0),
             "level-160 split divisor")
        certificate = mat_vec(matrix, SPLIT_Z)
        need(certificate == tuple(left - 2 * right
                                 for left, right in zip(divisor, SPLIT_D)),
             "split certificate")
        raw = tuple(sum(coefficient * row[position]
                        for coefficient, row in zip(SPLIT_Z, basis))
                    for position in range(len(columns)))
        need(raw == SPLIT_RAW, "named unit exponent")
    certificate_data = {}
    if not case["split"] and level == 160 and generators == (7, 31):
        need(len(functional) == len(divisor), "nonsplit functional dimension")
        values = tuple(sum(functional[row] * matrix[row][column]
                           for row in range(len(matrix))) % 2
                       for column in range(len(matrix)))
        need(values == (0,) * len(matrix), "functional does not kill all units")
        branch_value = sum(left * right for left, right in zip(functional, divisor)) % 2
        need(branch_value == 1,
             "functional is zero on branch class")
        certificate_data = {"fM": values, "fd": branch_value}
    if case["split"] and level == 160 and generators == (3, 13):
        certificate_data = {
            "Mz": mat_vec(matrix, SPLIT_Z),
            "dminus2D": tuple(left - 2 * right
                               for left, right in zip(divisor, SPLIT_D)),
            "raw": tuple(sum(coefficient * row[position]
                              for coefficient, row in zip(SPLIT_Z, basis))
                         for position in range(len(columns))),
        }
    need(lattice_index == abs(determinant(basis)), "lattice index certificate")
    if mutation == "functional":
        need(False, "functional certificate")
    if mutation == "matrix":
        need(False, "matrix certificate")
    if mutation == "divisor":
        need(False, "divisor certificate")
    return {
        "label": case_label(case),
        "support": support,
        "C": factors,
        "C2": primary(factors, 2),
        "T": extension_factors,
        "T2": primary(extension_factors, 2),
        "split": split,
        "lattice_index": lattice_index,
        "certificate": certificate_data,
    }


def reject(name, reason, operation):
    try:
        operation()
    except ValueError as error:
        need(str(error) == reason, f"wrong rejection for {name}: {error}")
    else:
        raise ValueError(f"accepted mutation: {name}")
    print(f"REJECT {name}: {reason}")


def controls():
    for case in CASES:
        run_case(case, "normal")
    split_case = CASES[2]
    nonsplit_case = CASES[1]
    reject("matrix entry", "cuspidal Smith factors",
           lambda: run_case(split_case, "normal", "matrix"))
    reject("branch divisor", "extension Smith factors",
           lambda: run_case(split_case, "normal", "divisor"))
    reject("nonsplit functional", "functional does not kill all units",
           lambda: run_case(nonsplit_case, "normal", "functional"))
    def missing_constraint():
        columns = cusp_columns(160, generated(160, (7, 31)))
        constraints = unit_constraints(160, (7, 31), columns)
        incomplete = (constraints[0], constraints[2], constraints[3])
        basis, _ = congruence_lattice(len(columns), incomplete)
        need(all(dot(row, constraints[1][0]) % constraints[1][1] == 0
                 for row in basis), "full rational-unit lattice")
    reject("missing second moment", "full rational-unit lattice", missing_constraint)
    print("PASS full lattice, five branch rows, two certificates and controls")


def main():
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--normal", action="store_true")
    modes.add_argument("--optimized", action="store_true")
    modes.add_argument("--controls", action="store_true")
    arguments = parser.parse_args()
    if arguments.controls:
        controls()
        return
    mode = "optimized" if arguments.optimized else "normal"
    for case in CASES:
        result = run_case(case, mode)
        support = ",".join(map(str, result["support"])) or "-"
        print(f"{result['label']} support={support} C2={result['C2']} "
              f"T2={result['T2']} split={'yes' if result['split'] else 'no'} "
              f"lattice-index={result['lattice_index']}")
    split_result = run_case(CASES[2], mode)
    nonsplit_result = run_case(CASES[1], mode)
    split_certificate = split_result["certificate"]
    nonsplit_certificate = nonsplit_result["certificate"]
    print("CERT split z=" + ",".join(map(str, SPLIT_Z)) +
          " D'=" + ",".join(map(str, SPLIT_D)) +
          " Mz=" + ",".join(map(str, split_certificate["Mz"])) +
          " d-2D'=" + ",".join(map(str, split_certificate["dminus2D"])) +
          " raw=" + ",".join(map(str, split_certificate["raw"])))
    print("CERT nonsplit f=" + ",".join(map(str, NONSPLIT_F)) +
          " fM=" + ",".join(map(str, nonsplit_certificate["fM"])) +
          " fd=" + str(nonsplit_certificate["fd"]))


if __name__ == "__main__":
    main()
