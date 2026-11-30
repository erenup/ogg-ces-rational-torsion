"""Fail-closed verification of the projected A.1 matrices.

The script uses only the Python standard library.  It regenerates D_N from the
Bernoulli order formula, extracts M_N, H_N and R_N, and checks the five tests
listed in Appendix A.1 at N=25, 49 and 121.
"""

from fractions import Fraction
from math import gcd, prod
import sys


TEST_LEVELS = (25, 49, 121)
NU = int(
    "16124250474926726768381671787269819982773"
    "2769529077149551713640748318220623184795"
)

EXPECTED = {
    25: {
        "n": 12,
        "k": 3,
        "m": (227555,),
        "h": (),
        "r": (227555,),
        "det_m": 227555,
        "det_h": 1,
        "det_r": 227555,
    },
    49: {
        "n": 24,
        "k": 4,
        "m": (7, 52367710906884085342),
        "h": (2,),
        "r": (7, 26183855453442042671),
        "det_m": 366573976348188597394,
        "det_h": 2,
        "det_r": 183286988174094298697,
    },
    121: {
        "n": 60,
        "k": 6,
        "m": (11, 121, 605, 5 * NU),
        "h": (25,),
        "r": (11, 121, 121, NU),
        "det_m": 11 * 121 * 605 * 5 * NU,
        "det_h": 25,
        "det_r": 11 * 121 * 121 * NU,
    },
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bernoulli_two(value):
    return value * value - value + Fraction(1, 6)


def fractional_part(value):
    return value - (value.numerator // value.denominator)


def prime_factors(value):
    factors = set()
    candidate = 2
    remaining = value
    while candidate * candidate <= remaining:
        if remaining % candidate == 0:
            factors.add(candidate)
            while remaining % candidate == 0:
                remaining //= candidate
        candidate += 1
    if remaining > 1:
        factors.add(remaining)
    return factors


def determinant(matrix):
    """Return the exact determinant of a square integer or rational matrix."""

    size = len(matrix)
    if size == 0:
        return Fraction(1)
    require(all(len(row) == size for row in matrix), "determinant input is not square")
    work = [[Fraction(entry) for entry in row] for row in matrix]
    sign = 1
    previous_pivot = Fraction(1)
    for pivot_index in range(size - 1):
        pivot_row = next(
            (row_index for row_index in range(pivot_index, size)
             if work[row_index][pivot_index]),
            None,
        )
        require(pivot_row is not None, "singular matrix")
        if pivot_row != pivot_index:
            work[pivot_index], work[pivot_row] = work[pivot_row], work[pivot_index]
            sign = -sign
        pivot = work[pivot_index][pivot_index]
        for row_index in range(pivot_index + 1, size):
            for column_index in range(pivot_index + 1, size):
                numerator = (
                    work[row_index][column_index] * pivot
                    - work[row_index][pivot_index] * work[pivot_index][column_index]
                )
                work[row_index][column_index] = numerator / previous_pivot
            work[row_index][pivot_index] = Fraction(0)
        previous_pivot = pivot
    return sign * work[-1][-1]


def rank(matrix):
    if not matrix:
        return 0
    height = len(matrix)
    width = len(matrix[0])
    require(all(len(row) == width for row in matrix), "rank input is ragged")
    work = [[Fraction(entry) for entry in row] for row in matrix]
    pivot_row = 0
    for column_index in range(width):
        selected = next(
            (row_index for row_index in range(pivot_row, height)
             if work[row_index][column_index]),
            None,
        )
        if selected is None:
            continue
        work[pivot_row], work[selected] = work[selected], work[pivot_row]
        pivot = work[pivot_row][column_index]
        work[pivot_row] = [entry / pivot for entry in work[pivot_row]]
        for row_index in range(height):
            if row_index == pivot_row:
                continue
            multiplier = work[row_index][column_index]
            if multiplier:
                work[row_index] = [
                    entry - multiplier * pivot_entry
                    for entry, pivot_entry in zip(work[row_index], work[pivot_row])
                ]
        pivot_row += 1
        if pivot_row == height:
            break
    return pivot_row


def smith_diagonal(matrix):
    """Return the diagonal entries of a full-rank integer Smith form."""

    require(matrix and matrix[0], "empty Smith input")
    work = [list(row) for row in matrix]
    height = len(work)
    width = len(work[0])
    require(all(len(row) == width for row in work), "Smith input is ragged")
    diagonal = []
    pivot_index = 0
    while pivot_index < min(height, width):
        pivot_position = None
        for row_index in range(pivot_index, height):
            for column_index in range(pivot_index, width):
                value = work[row_index][column_index]
                if value and (
                    pivot_position is None
                    or abs(value) < abs(work[pivot_position[0]][pivot_position[1]])
                ):
                    pivot_position = (row_index, column_index)
        if pivot_position is None:
            break
        row_index, column_index = pivot_position
        work[pivot_index], work[row_index] = work[row_index], work[pivot_index]
        for row in work:
            row[pivot_index], row[column_index] = row[column_index], row[pivot_index]

        while True:
            changed = False
            for row_index in range(pivot_index + 1, height):
                value = work[row_index][pivot_index]
                if not value:
                    continue
                quotient = value // work[pivot_index][pivot_index]
                work[row_index] = [
                    entry - quotient * pivot_entry
                    for entry, pivot_entry in zip(work[row_index], work[pivot_index])
                ]
                if work[row_index][pivot_index]:
                    changed = True
            for column_index in range(pivot_index + 1, width):
                value = work[pivot_index][column_index]
                if not value:
                    continue
                quotient = value // work[pivot_index][pivot_index]
                for row_index in range(height):
                    work[row_index][column_index] -= (
                        quotient * work[row_index][pivot_index]
                    )
                if work[pivot_index][column_index]:
                    changed = True
            if not changed:
                pivot = work[pivot_index][pivot_index]
                bad_entry = next(
                    (
                        (row_index, column_index)
                        for row_index in range(pivot_index + 1, height)
                        for column_index in range(pivot_index + 1, width)
                        if work[row_index][column_index] % pivot
                    ),
                    None,
                )
                if bad_entry is None:
                    break
                row_index, _ = bad_entry
                work[pivot_index] = [
                    first + second
                    for first, second in zip(work[pivot_index], work[row_index])
                ]
                continue

            row_position = None
            for row_index in range(pivot_index, height):
                value = work[row_index][pivot_index]
                if value and (
                    row_position is None
                    or abs(value) < abs(work[row_position][pivot_index])
                ):
                    row_position = row_index
            require(row_position is not None, "Smith reduction lost a pivot row")
            work[pivot_index], work[row_position] = work[row_position], work[pivot_index]
            column_position = None
            for column_index in range(pivot_index, width):
                value = work[pivot_index][column_index]
                if value and (
                    column_position is None
                    or abs(value) < abs(work[pivot_index][column_position])
                ):
                    column_position = column_index
            require(column_position is not None, "Smith reduction lost a pivot column")
            for row in work:
                row[pivot_index], row[column_position] = (
                    row[column_position],
                    row[pivot_index],
                )

        diagonal.append(abs(work[pivot_index][pivot_index]))
        pivot_index += 1
    require(all(value > 0 for value in diagonal), "nonpositive Smith factor")
    require(
        all(right % left == 0 for left, right in zip(diagonal, diagonal[1:])),
        "Smith factors do not divide successively",
    )
    return diagonal


def row_basis_by_pivots(matrix, pivot_columns):
    """Split a row lattice into pivot rows and rows vanishing on pivots."""

    remaining = [list(row) for row in matrix]
    pivot_rows = []
    for column_index in pivot_columns:
        nonzero = [row for row in remaining if row[column_index]]
        if not nonzero:
            continue
        while sum(bool(row[column_index]) for row in remaining) > 1:
            nonzero = sorted(
                (row for row in remaining if row[column_index]),
                key=lambda row: abs(row[column_index]),
            )
            pivot = nonzero[0]
            for row in nonzero[1:]:
                quotient = row[column_index] // pivot[column_index]
                for entry_index in range(len(row)):
                    row[entry_index] -= quotient * pivot[entry_index]
        pivot = next(row for row in remaining if row[column_index])
        remaining.remove(pivot)
        pivot_rows.append(pivot)
    return pivot_rows, remaining


def primitive_root(modulus, phi):
    for candidate in range(2, modulus):
        if gcd(candidate, modulus) != 1:
            continue
        if all(pow(candidate, phi // factor, modulus) != 1 for factor in prime_factors(phi)):
            return candidate
    raise ValueError(f"no primitive root found modulo {modulus}")


def orbit_data(prime):
    level = prime * prime
    half = (level - 1) // 2
    upper = (prime + 1) // 2
    orbits = [("Z0", None)]
    orbits.extend(("Zx", index) for index in range(1, upper))
    orbits.extend(
        ("rational", index)
        for index in range(1, half + 1)
        if index % prime
    )
    sizes = [prime * (prime - 1) // 2]
    sizes.extend([prime - 1] * (upper - 1))
    sizes.extend([1] * (len(orbits) - upper))
    require(len(orbits) == half + 1, "incorrect cusp-orbit count")
    return orbits, sizes, half, upper


def lattice_basis(prime):
    level = prime * prime
    half = (level - 1) // 2
    basis = [[0] * half for _ in range(half)]
    basis[0][0] = 12 * level
    for index in range(2, half + 1):
        coefficient = next(
            (
                value
                for value in range(12 * level)
                if value % 12 == 1 and (value - index * index) % level == 0
            ),
            None,
        )
        require(coefficient is not None, "failed to construct the unit lattice basis")
        basis[index - 1][index - 1] = 1
        basis[index - 1][0] = -coefficient
    return basis


def cusp_order(exponents, orbit, prime):
    level = prime * prime
    orbit_kind, index = orbit
    if orbit_kind == "Z0":
        return Fraction(sum(exponents), 12)
    if orbit_kind == "Zx":
        return Fraction(prime, 2) * sum(
            coefficient * bernoulli_two(fractional_part(Fraction(index * column, prime)))
            for column, coefficient in enumerate(exponents, 1)
        )
    return Fraction(level, 2) * sum(
        coefficient * bernoulli_two(fractional_part(Fraction(index * column, level)))
        for column, coefficient in enumerate(exponents, 1)
    )


def divisor_matrix(prime):
    orbits, orbit_sizes, half, upper = orbit_data(prime)
    matrix = []
    for exponents in lattice_basis(prime):
        row = [cusp_order(exponents, orbit, prime) for orbit in orbits]
        require(all(value.denominator == 1 for value in row), "nonintegral cusp order")
        integer_row = [value.numerator for value in row]
        require(
            sum(size * value for size, value in zip(orbit_sizes, integer_row)) == 0,
            "nonzero orbit-weighted degree",
        )
        matrix.append(integer_row)
    return matrix, orbits, half, upper


def yang_order(prime):
    level = prime * prime
    phi = prime * (prime - 1)
    character_group_order = phi // 2
    generator = primitive_root(level, phi)
    coefficients = [
        level * bernoulli_two(Fraction(pow(generator, index, level), level))
        for index in range(character_group_order)
    ]
    circulant = [
        [
            coefficients[(column - row) % character_group_order]
            for column in range(character_group_order)
        ]
        for row in range(character_group_order)
    ]
    all_character_product = determinant(circulant)
    principal_value = sum(coefficients, Fraction(0))
    nonprincipal_product = all_character_product / principal_value
    result = Fraction(prime ** (prime - 2), 2 ** (character_group_order - 1))
    result *= nonprincipal_product
    require(result.denominator == 1, "Yang class-number expression is not integral")
    return abs(result.numerator)


def nontrivial_factors(diagonal):
    return tuple(value for value in diagonal if value != 1)


def check_level(prime):
    level = prime * prime
    expected = EXPECTED[level]
    matrix, orbits, half, upper = divisor_matrix(prime)
    require(len(matrix) == expected["n"], f"N={level}: wrong D_N row count")
    require(len(matrix[0]) == expected["n"] + 1, f"N={level}: wrong D_N column count")
    require(rank(matrix) == expected["n"], f"N={level}: check (1), rank D_N")

    projection = [row[:upper] for row in matrix]
    require(rank(projection) == upper, f"N={level}: check (1), rank of first columns")

    matrix_m = [row[:-1] for row in matrix]
    diagonal_m = smith_diagonal(matrix_m)
    factors_m = nontrivial_factors(diagonal_m)
    require(factors_m == expected["m"], f"N={level}: M_N Smith factors mismatch")
    require(abs(determinant(matrix_m).numerator) == expected["det_m"],
            f"N={level}: M_N determinant mismatch")

    diagonal_h = smith_diagonal(projection)
    factors_h = nontrivial_factors(diagonal_h)
    require(factors_h == expected["h"], f"N={level}: H_N Smith factors mismatch")
    require(prod(diagonal_h) == expected["det_h"], f"N={level}: H_N determinant mismatch")

    pivot_rows, remainder = row_basis_by_pivots(matrix, range(upper))
    require(len(pivot_rows) == upper, f"N={level}: failed H_N row reduction")
    require(len(remainder) == expected["n"] - upper, f"N={level}: wrong R_N row count")
    require(
        all(all(value == 0 for value in row[:upper]) for row in remainder),
        f"N={level}: R_N rows do not vanish on projected cusps",
    )
    matrix_r = [row[upper:-1] for row in remainder]
    require(all(len(row) == expected["n"] - upper for row in matrix_r),
            f"N={level}: wrong R_N column count")
    diagonal_r = smith_diagonal(matrix_r)
    factors_r = nontrivial_factors(diagonal_r)
    require(factors_r == expected["r"], f"N={level}: R_N Smith factors mismatch")
    require(abs(determinant(matrix_r).numerator) == expected["det_r"],
            f"N={level}: R_N determinant mismatch")

    require(
        expected["det_m"] == expected["det_h"] * expected["det_r"],
        f"N={level}: determinant factorization mismatch",
    )
    require(yang_order(prime) == expected["det_r"], f"N={level}: check (3), Yang order")

    if level == 49:
        require(
            all(sum(row[:upper]) % 2 == 0 for row in matrix),
            "N=49: check (4), parity condition",
        )
    if level == 121:
        coefficients = (20, 16, 6, 11, 21, 1)
        require(
            all(
                sum(coefficient * value for coefficient, value in zip(coefficients, row[:upper]))
                % 25 == 0
                for row in matrix
            ),
            "N=121: check (4), mod-25 condition",
        )

    all_one_exponents = [1] * half
    require(sum(all_one_exponents) % 12 == 0, f"N={level}: check (5), weight congruence")
    require(sum(index * index for index in range(1, half + 1)) % level == 0,
            f"N={level}: check (5), level congruence")
    divisor = [cusp_order(all_one_exponents, orbit, prime) for orbit in orbits]
    expected_eta_order = (level - 1) // 24
    require(divisor[0] == expected_eta_order, f"N={level}: check (5), Z_0 order")
    require(all(value == 0 for value in divisor[1:upper]),
            f"N={level}: check (5), nonrational cusp orders")
    require(all(value == -expected_eta_order for value in divisor[upper:]),
            f"N={level}: check (5), rational cusp orders")

    print(
        f"PASS N={level}: M_N={factors_m or ('1',)}, "
        f"H_N={factors_h or ('1',)}, R_N={factors_r or ('1',)}"
    )


def main():
    try:
        for prime in (5, 7, 11):
            check_level(prime)
    except (ArithmeticError, ValueError, TypeError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    print("PASS A.1 checks at N=25,49,121")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
