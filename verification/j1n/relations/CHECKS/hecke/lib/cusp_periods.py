#!/usr/bin/env python3
"""Exact Yang-unit presentation for the rational cuspidal group of X_1(N)."""

from __future__ import annotations

import argparse
import hashlib
import math
import sys
from fractions import Fraction
from pathlib import Path


def fail(message):
    raise ValueError(message)


def gcd_many(values):
    result = 0
    for value in values:
        result = math.gcd(result, abs(value))
    return result


def extended_gcd(first, second):
    if first == 0 and second == 0:
        return 0, 0, 0
    first_sign = 1 if first >= 0 else -1
    second_sign = 1 if second >= 0 else -1
    a = abs(first)
    b = abs(second)
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        quotient = old_r // r
        old_r, r = r, old_r - quotient * r
        old_s, s = s, old_s - quotient * s
        old_t, t = t, old_t - quotient * t
    return old_r, old_s * first_sign, old_t * second_sign


def identity(size):
    return [[1 if row == column else 0 for column in range(size)] for row in range(size)]


def matrix_copy(matrix):
    return [row[:] for row in matrix]


def matrix_multiply(left, right):
    if not left or not right:
        return []
    if len(left[0]) != len(right):
        fail("matrix dimensions do not match")
    right_transposed = list(zip(*right))
    return [
        [sum(value * other for value, other in zip(row, column)) for column in right_transposed]
        for row in left
    ]


def matrix_vector_multiply(matrix, vector):
    if not matrix:
        return []
    if len(matrix[0]) != len(vector):
        fail("matrix and vector dimensions do not match")
    return [sum(value * entry for value, entry in zip(row, vector)) for row in matrix]


def transpose(matrix):
    return [list(column) for column in zip(*matrix)] if matrix else []


def row_times_matrix(row, matrix):
    if len(row) != len(matrix):
        fail("row and matrix dimensions do not match")
    if not matrix:
        return []
    return [sum(row[index] * matrix[index][column] for index in range(len(matrix))) for column in range(len(matrix[0]))]


def determinant_bareiss(matrix):
    if not matrix:
        return 1
    size = len(matrix)
    if any(len(row) != size for row in matrix):
        fail("determinant requires a square matrix")
    reduced = matrix_copy(matrix)
    sign = 1
    previous = 1
    for pivot_index in range(size - 1):
        pivot_row = next(
            (row for row in range(pivot_index, size) if reduced[row][pivot_index] != 0),
            None,
        )
        if pivot_row is None:
            return 0
        if pivot_row != pivot_index:
            swap_rows(reduced, pivot_index, pivot_row)
            sign = -sign
        pivot = reduced[pivot_index][pivot_index]
        for row in range(pivot_index + 1, size):
            for column in range(pivot_index + 1, size):
                numerator = (
                    reduced[row][column] * pivot
                    - reduced[row][pivot_index] * reduced[pivot_index][column]
                )
                if numerator % previous != 0:
                    fail("Bareiss division was not exact")
                reduced[row][column] = numerator // previous
        for row in range(pivot_index + 1, size):
            reduced[row][pivot_index] = 0
        previous = pivot
    return sign * reduced[-1][-1]


def p_adic_valuation(value, prime, cap=None):
    if prime <= 1:
        fail("the p-adic valuation requires a prime greater than one")
    if value == 0:
        return cap if cap is not None else 0
    value = abs(value)
    result = 0
    while value % prime == 0 and (cap is None or result < cap):
        value //= prime
        result += 1
    return result


def p_adic_smith_exponents(matrix, prime, determinant=None):
    """Return the sorted p-adic valuations of the Smith factors."""
    if not matrix or any(len(row) != len(matrix) for row in matrix):
        fail("p-adic Smith reduction requires a nonempty square matrix")
    if prime < 2:
        fail("the p-adic Smith prime must be at least two")
    if determinant is None:
        determinant = determinant_bareiss(matrix)
    determinant = abs(determinant)
    if determinant == 0:
        fail("p-adic Smith reduction requires a full-rank matrix")
    determinant_valuation = p_adic_valuation(determinant, prime)
    precision = determinant_valuation + 1
    modulus = prime ** precision
    size = len(matrix)
    reduced = [[value % modulus for value in row] for row in matrix]
    exponents = []
    for pivot_index in range(size):
        pivot_position = None
        pivot_valuation = precision
        for row in range(pivot_index, size):
            for column in range(pivot_index, size):
                value = reduced[row][column]
                valuation = p_adic_valuation(value, prime, precision)
                if valuation < pivot_valuation:
                    pivot_position = (row, column)
                    pivot_valuation = valuation
        if pivot_position is None:
            fail("p-adic Smith reduction lost a nonzero pivot")
        pivot_row, pivot_column = pivot_position
        swap_rows(reduced, pivot_index, pivot_row)
        for row in reduced:
            row[pivot_index], row[pivot_column] = row[pivot_column], row[pivot_index]
        prime_power = prime ** pivot_valuation
        unit_modulus = prime ** (precision - pivot_valuation)
        unit = (reduced[pivot_index][pivot_index] // prime_power) % unit_modulus
        try:
            unit_inverse = pow(unit, -1, unit_modulus)
        except ValueError:
            fail("p-adic pivot was not a unit after removing its valuation")
        for row in range(pivot_index + 1, size):
            coefficient = (
                (reduced[row][pivot_index] // prime_power) * unit_inverse
            ) % unit_modulus
            if coefficient:
                reduced[row] = [
                    (left - coefficient * right) % modulus
                    for left, right in zip(reduced[row], reduced[pivot_index])
                ]
        for column in range(pivot_index + 1, size):
            coefficient = (
                (reduced[pivot_index][column] // prime_power) * unit_inverse
            ) % unit_modulus
            if coefficient:
                for row in range(pivot_index + 1, size):
                    reduced[row][column] = (
                        reduced[row][column]
                        - coefficient * reduced[row][pivot_index]
                    ) % modulus
                reduced[pivot_index][column] = (
                    reduced[pivot_index][column]
                    - coefficient * reduced[pivot_index][pivot_index]
                ) % modulus
        if any(reduced[row][pivot_index] for row in range(pivot_index + 1, size)):
            fail("p-adic row elimination did not clear the pivot column")
        if any(reduced[pivot_index][column] for column in range(pivot_index + 1, size)):
            fail("p-adic column elimination did not clear the pivot row")
        exponents.append(pivot_valuation)
    if sum(exponents) != determinant_valuation:
        fail("p-adic Smith exponents do not match the determinant valuation")
    return exponents


def row_unimodular_reduction(row):
    """Return U with row*U=(g,0,...,0), where U is unimodular."""
    size = len(row)
    transform = identity(size)
    reduced = row[:]
    for index in range(1, size):
        first = reduced[0]
        second = reduced[index]
        if second == 0:
            continue
        divisor, coefficient_first, coefficient_second = extended_gcd(first, second)
        if divisor == 0:
            continue
        first_column = [transform[row_index][0] for row_index in range(size)]
        second_column = [transform[row_index][index] for row_index in range(size)]
        first_multiplier = coefficient_first
        second_multiplier = coefficient_second
        second_first_multiplier = -(second // divisor)
        second_second_multiplier = first // divisor
        for row_index in range(size):
            transform[row_index][0] = (
                first_multiplier * first_column[row_index]
                + second_multiplier * second_column[row_index]
            )
            transform[row_index][index] = (
                second_first_multiplier * first_column[row_index]
                + second_second_multiplier * second_column[row_index]
            )
        reduced[0] = divisor
        reduced[index] = 0
    if reduced and reduced[0] < 0:
        for row_index in range(size):
            transform[row_index][0] = -transform[row_index][0]
        reduced[0] = -reduced[0]
    return transform, reduced


def lattice_kernel_of_congruence(basis, row, modulus):
    if modulus <= 0:
        fail("a congruence modulus must be positive")
    if modulus == 1:
        return basis
    values = row_times_matrix(row, basis)
    transform, reduced = row_unimodular_reduction(values)
    common = reduced[0] if reduced else 0
    multiplier = modulus // math.gcd(modulus, common)
    transformed_basis = matrix_multiply(basis, transform)
    for row_index in range(len(transformed_basis)):
        transformed_basis[row_index][0] *= multiplier
    return transformed_basis


def congruence_lattice(rows_and_moduli, size):
    basis = identity(size)
    for row, modulus in rows_and_moduli:
        basis = lattice_kernel_of_congruence(basis, row, modulus)
    return basis


def swap_rows(matrix, first, second):
    if first != second:
        matrix[first], matrix[second] = matrix[second], matrix[first]


def swap_columns(matrix, first, second):
    if first != second:
        for row in matrix:
            row[first], row[second] = row[second], row[first]


def smith_normal_form(matrix, track_transforms=True):
    """Return (U, diagonal, V) with U*A*V diagonal and U,V unimodular."""
    if not matrix or not matrix[0]:
        return [], [], []
    row_count = len(matrix)
    column_count = len(matrix[0])
    reduced = matrix_copy(matrix)
    left = identity(row_count) if track_transforms else None
    right = identity(column_count) if track_transforms else None

    def row_add(target, source, multiplier):
        if multiplier == 0:
            return
        for column in range(column_count):
            reduced[target][column] += multiplier * reduced[source][column]
        if track_transforms:
            for column in range(row_count):
                left[target][column] += multiplier * left[source][column]

    def row_scale(target, multiplier):
        for column in range(column_count):
            reduced[target][column] *= multiplier
        if track_transforms:
            for column in range(row_count):
                left[target][column] *= multiplier

    def column_add(target, source, multiplier):
        if multiplier == 0:
            return
        for row in range(row_count):
            reduced[row][target] += multiplier * reduced[row][source]
        if track_transforms:
            for row in range(column_count):
                right[row][target] += multiplier * right[row][source]

    pivot_index = 0
    while pivot_index < row_count and pivot_index < column_count:
        nonzero = None
        for row in range(pivot_index, row_count):
            for column in range(pivot_index, column_count):
                if reduced[row][column] != 0:
                    nonzero = (row, column)
                    break
            if nonzero is not None:
                break
        if nonzero is None:
            break
        swap_rows(reduced, pivot_index, nonzero[0])
        if track_transforms:
            swap_rows(left, pivot_index, nonzero[0])
        swap_columns(reduced, pivot_index, nonzero[1])
        if track_transforms:
            swap_columns(right, pivot_index, nonzero[1])

        while True:
            changed = False
            pivot = reduced[pivot_index][pivot_index]
            for row in range(pivot_index + 1, row_count):
                entry = reduced[row][pivot_index]
                if entry == 0:
                    continue
                quotient = entry // pivot
                row_add(row, pivot_index, -quotient)
                remainder = reduced[row][pivot_index]
                if remainder != 0:
                    swap_rows(reduced, row, pivot_index)
                    if track_transforms:
                        swap_rows(left, row, pivot_index)
                    changed = True
                    break
            if changed:
                continue
            pivot = reduced[pivot_index][pivot_index]
            for column in range(pivot_index + 1, column_count):
                entry = reduced[pivot_index][column]
                if entry == 0:
                    continue
                quotient = entry // pivot
                column_add(column, pivot_index, -quotient)
                remainder = reduced[pivot_index][column]
                if remainder != 0:
                    swap_columns(reduced, column, pivot_index)
                    if track_transforms:
                        swap_columns(right, column, pivot_index)
                    changed = True
                    break
            if changed:
                continue
            if any(reduced[row][pivot_index] != 0 for row in range(pivot_index + 1, row_count)):
                continue
            if any(reduced[pivot_index][column] != 0 for column in range(pivot_index + 1, column_count)):
                continue
            pivot = reduced[pivot_index][pivot_index]
            bad_entry = None
            for row in range(pivot_index + 1, row_count):
                for column in range(pivot_index + 1, column_count):
                    if reduced[row][column] % pivot != 0:
                        bad_entry = (row, column)
                        break
                if bad_entry is not None:
                    break
            if bad_entry is None:
                break
            row_add(pivot_index, bad_entry[0], 1)
        if reduced[pivot_index][pivot_index] < 0:
            row_scale(pivot_index, -1)
        pivot_index += 1

    diagonal = []
    for index in range(min(row_count, column_count)):
        value = reduced[index][index]
        if value != 0:
            diagonal.append(abs(value))
    for row in range(row_count):
        for column in range(column_count):
            if row != column and reduced[row][column] != 0:
                fail("Smith reduction left an off-diagonal entry")
    for index in range(1, len(diagonal)):
        if diagonal[index - 1] == 0 or diagonal[index] % diagonal[index - 1] != 0:
            fail("Smith diagonal is not in invariant-factor order")
    return left, diagonal, right


def invert_matrix(matrix):
    size = len(matrix)
    if size == 0 or any(len(row) != size for row in matrix):
        fail("only nonempty square matrices can be inverted")
    augmented = [
        [Fraction(value) for value in row] + [Fraction(1 if row_index == column else 0) for column in range(size)]
        for row_index, row in enumerate(matrix)
    ]
    for column in range(size):
        pivot = None
        for row in range(column, size):
            if augmented[row][column] != 0:
                pivot = row
                break
        if pivot is None:
            fail("singular matrix")
        augmented[column], augmented[pivot] = augmented[pivot], augmented[column]
        divisor = augmented[column][column]
        augmented[column] = [entry / divisor for entry in augmented[column]]
        for row in range(size):
            if row == column:
                continue
            multiplier = augmented[row][column]
            if multiplier:
                augmented[row] = [
                    left - multiplier * right
                    for left, right in zip(augmented[row], augmented[column])
                ]
    return [row[size:] for row in augmented]


def invariant_factors(matrix):
    _, diagonal, _ = smith_normal_form(matrix, track_transforms=False)
    return [value for value in diagonal if value > 1]


def canonical_cusp(x, y, level):
    divisor = math.gcd(y, level) if y else level
    first = (x % divisor, y % level)
    second = ((-x) % divisor, (-y) % level)
    return min(first, second)


def cusp_states(level):
    states = set()
    for y in range(level):
        divisor = math.gcd(y, level) if y else level
        for x in range(divisor):
            if math.gcd(x, divisor) == 1:
                states.add(canonical_cusp(x, y, level))
    return sorted(states)


def unit_residues(level):
    return [value for value in range(1, level) if math.gcd(value, level) == 1]


def cusp_orbits(level):
    states = set(cusp_states(level))
    units = unit_residues(level)
    orbits = []
    while states:
        state = min(states)
        orbit = {
            canonical_cusp(state[0], unit * state[1], level)
            for unit in units
        }
        if not orbit.issubset(states):
            fail("Galois action did not preserve the cusp set")
        states.difference_update(orbit)
        orbits.append(sorted(orbit))
    orbits.sort(key=lambda orbit: (0 if (1, 0) in orbit else 1, orbit[0]))
    base_index = next((index for index, orbit in enumerate(orbits) if (1, 0) in orbit), None)
    if base_index is None:
        fail("the rational infinity cusp was not found")
    if base_index != 0:
        orbits[0], orbits[base_index] = orbits[base_index], orbits[0]
    return orbits


def bernoulli_two(argument):
    return argument * argument - argument + Fraction(1, 6)


def yang_order(level, cusp, g):
    x, y = cusp
    divisor = math.gcd(y, level) if y else level
    argument = Fraction((x * g) % divisor, divisor)
    return Fraction(divisor, 2) * bernoulli_two(argument)


def yang_lattice(level, odd_conditions=True):
    groups = unit_representatives(level)
    size = len(groups)
    rows_and_moduli = [( [1] * size, 12 )]
    if level % 2 == 0 and not odd_conditions:
        rows_and_moduli.append(([g for g in groups], 2))
        rows_and_moduli.append(([g * g for g in groups], 2 * level))
    else:
        rows_and_moduli.append(([g * g for g in groups], level))
    return groups, congruence_lattice(rows_and_moduli, size)


def unit_representatives(level):
    return list(range(1, level // 2 + 1))


def orbit_divisor_matrix(level, basis, orbits, groups):
    expected_rank = len(groups)
    if len(basis) != expected_rank or any(len(row) != expected_rank for row in basis):
        fail("unit lattice has the wrong rank")
    unit_orders = [
        [yang_order(level, orbit[0], g) for g in groups]
        for orbit in orbits
    ]
    for orbit_index, orbit in enumerate(orbits):
        for cusp in orbit[1:]:
            for group_index, g in enumerate(groups):
                if yang_order(level, cusp, g) != unit_orders[orbit_index][group_index]:
                    fail("Yang order is not constant on a Galois orbit")
    orders = []
    for orbit_orders in unit_orders:
        orders.append([
            sum(orbit_orders[group_index] * basis[group_index][column] for group_index in range(expected_rank))
            for column in range(expected_rank)
        ])
    for row in orders:
        if any(value.denominator != 1 for value in row):
            fail("a Yang lattice vector has a nonintegral cusp order")
    integer_orders = [[value.numerator for value in row] for row in orders]
    for column in range(expected_rank):
        weighted_degree = sum(
            len(orbits[orbit_index]) * integer_orders[orbit_index][column]
            for orbit_index in range(len(orbits))
        )
        if weighted_degree != 0:
            fail("a modular unit divisor has nonzero degree")
    return integer_orders


def group_from_unit_lattice(level, odd_conditions=False):
    groups, basis = yang_lattice(level, odd_conditions=odd_conditions)
    orbits = cusp_orbits(level)
    if len(orbits) != len(groups) + 1:
        fail("cusp orbit count does not match the Yang index set")
    orders = orbit_divisor_matrix(level, basis, orbits, groups)
    principal = orders[1:]
    smith_left, smith_diagonal, _ = smith_normal_form(principal)
    rational_invariants = [value for value in smith_diagonal if value > 1]
    return {
        "level": level,
        "groups": groups,
        "lattice_basis": basis,
        "cusps": cusp_states(level),
        "orbits": orbits,
        "orders": orders,
        "principal_matrix": principal,
        "smith_left": smith_left,
        "smith_diagonal": smith_diagonal,
        "rational_invariants": rational_invariants,
    }


def infinity_subgroup_invariants(result):
    infinity_indices = [
        index for index, orbit in enumerate(result["orbits"])
        if all(cusp[1] == 0 for cusp in orbit)
    ]
    coordinate_indices = [index - 1 for index in infinity_indices if index != 0]
    if not coordinate_indices:
        return []
    smith_left = result["smith_left"]
    smith_diagonal = result["smith_diagonal"]
    congruence_rows = [
        ([smith_left[row][column] for column in coordinate_indices], smith_diagonal[row])
        for row in range(len(smith_diagonal))
        if smith_diagonal[row] > 1
    ]
    intersection_basis = congruence_lattice(congruence_rows, len(coordinate_indices))
    return invariant_factors(intersection_basis)


def invariant_string(values):
    return ",".join(str(value) for value in values) if values else "1"


def table_line(result):
    return "\t".join([
        str(result["level"]),
        invariant_string(result["rational_invariants"]),
        invariant_string(result["infinity_invariants"]),
        str(len(result["cusps"])),
        str(len(result["orbits"])),
    ])
