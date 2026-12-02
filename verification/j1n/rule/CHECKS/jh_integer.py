"""Integral row lattices, using bounded Hermite elimination and exact arithmetic."""

from fractions import Fraction
from math import gcd, lcm, prod


def need(condition, message):
    if not condition:
        raise ValueError(message)


def identity(size):
    return [[int(row == col) for col in range(size)] for row in range(size)]


def dot(first, second):
    need(len(first) == len(second), 'dot dimension')
    return sum(left * right for left, right in zip(first, second) if left and right)


def multiply(first, second):
    columns = list(zip(*second))
    return [[dot(row, col) for col in columns] for row in first]


def combine(row, matrix):
    return [dot(row, col) for col in zip(*matrix)]


def bezout(first, second):
    old, new, coef, next_coef = first, second, 1, 0
    while new:
        quotient, rest = divmod(old, new)
        old, new, coef, next_coef = new, rest, next_coef, coef - quotient * next_coef
    sign = 1 if old >= 0 else -1
    return abs(old), sign * coef, sign * ((old - coef * first) // second) if second else 0


def determinant(matrix):
    size = len(matrix)
    if not size:
        return 1
    reduced = [list(row) for row in matrix]
    sign, prior = 1, 1
    for index in range(size - 1):
        pivot = next((row for row in range(index, size) if reduced[row][index]), None)
        if pivot is None:
            return 0
        if pivot != index:
            reduced[index], reduced[pivot] = reduced[pivot], reduced[index]
            sign = -sign
        lead = reduced[index][index]
        for row in range(index + 1, size):
            for col in range(index + 1, size):
                number = lead * reduced[row][col] - reduced[row][index] * reduced[index][col]
                need(number % prior == 0, 'Bareiss nonexact division')
                reduced[row][col] = number // prior
        prior = lead
    return sign * reduced[-1][-1]


def reduce_row(vector, basis):
    result = list(vector)
    for index, row in enumerate(basis):
        quotient = result[index] // row[index]
        if quotient:
            for col in range(index, len(row)):
                result[col] -= quotient * row[col]
    return result


def index_of(basis):
    return prod(row[index] for index, row in enumerate(basis))


def hermite(rows, size, bound=None):
    if not size:
        return []
    if bound is None:
        need(len(rows) == size, 'square basis or annihilator required')
        bound = abs(determinant(rows))
        square = True
    else:
        square = False
    need(bound > 0 and all(len(row) == size for row in rows), 'non-full Hermite input')
    if bound == 1:
        return identity(size)
    active = [[value % bound for value in row] for row in rows]
    result = []
    for index in range(size):
        pivot = [0] * size
        pivot[index] = bound
        tail = []
        for row in active:
            lower = row[index]
            if lower:
                upper = pivot[index]
                if lower % upper == 0:
                    row = [0] * (index + 1) + [(row[col] - (lower // upper) * pivot[col]) % bound for col in range(index + 1, size)]
                else:
                    common, left, right = bezout(upper, lower)
                    new = [0] * index + [common] + [(left * pivot[col] + right * row[col]) % bound for col in range(index + 1, size)]
                    row = [0] * (index + 1) + [((upper // common) * row[col] - (lower // common) * pivot[col]) % bound for col in range(index + 1, size)]
                    pivot = new
            if any(row):
                tail.append(row)
        result.append(pivot)
        active = tail
    for index in reversed(range(size)):
        for col in range(index + 1, size):
            quotient = result[index][col] // result[col][col]
            if quotient:
                for pos in range(col, size):
                    result[index][pos] -= quotient * result[col][pos]
    if square:
        need(index_of(result) == bound, 'Hermite determinant mismatch')
    need(all(not any(reduce_row(row, result)) for row in rows), 'lost lattice generator')
    return result


def coordinates(vector, triangular):
    remaining = list(vector)
    result = []
    for index, row in enumerate(triangular):
        coef = Fraction(remaining[index], row[index])
        result.append(coef)
        if coef:
            for col in range(index + 1, len(row)):
                remaining[col] -= coef * row[col]
    return result


def integral(values):
    need(all(Fraction(value).denominator == 1 for value in values), 'nonintegral inclusion')
    return [int(value) for value in values]


def impose(basis, weights, modulus):
    size = len(basis)
    residues = [dot(row, weights) % modulus for row in basis]
    if not any(residues):
        return basis
    bound = index_of(basis) * (modulus // gcd(modulus, *residues))
    first = next(index for index, value in enumerate(residues) if value)
    work = [row[:] for row in basis]
    work[0], work[first] = work[first], work[0]
    residues[0], residues[first] = residues[first], residues[0]
    for index in range(1, size):
        lower = residues[index]
        if not lower:
            continue
        upper = residues[0]
        common, left, right = bezout(upper, lower)
        work[0], work[index] = ([left * top + right * bottom for top, bottom in zip(work[0], work[index])],
                                [(upper // common) * bottom - (lower // common) * top for top, bottom in zip(work[0], work[index])])
        residues[0] = common
    factor = modulus // gcd(modulus, residues[0])
    work[0] = [factor * value for value in work[0]]
    result = hermite(work, size, bound)
    need(index_of(result) == bound and all(dot(row, weights) % modulus == 0 for row in result), 'wrong congruence index')
    return result


def constraints(size, conditions):
    basis = identity(size)
    for weights, modulus in conditions:
        basis = impose(basis, weights, modulus)
    return basis


def preimage(mapping, target):
    rows = [coordinates(row, target) for row in mapping]
    conditions = []
    for column in zip(*rows):
        denominator = lcm(*(value.denominator for value in column))
        if denominator != 1:
            conditions.append((integral([value * denominator for value in column]), denominator))
    return constraints(len(mapping), conditions)


def smith(matrix):
    remaining = hermite(matrix, len(matrix))
    diagonal = []
    while remaining:
        size = len(remaining)
        bound = index_of(remaining)
        for col in range(1, size):
            lower = remaining[0][col]
            if not lower:
                continue
            upper = remaining[0][0]
            common, left, right = bezout(upper, lower)
            for row in remaining:
                top, bottom = row[0], row[col]
                row[0], row[col] = left * top + right * bottom, (upper // common) * bottom - (lower // common) * top
        lead = remaining[0][0]
        if any(row[0] % lead for row in remaining[1:]):
            remaining = hermite(remaining, size, bound)
            need(remaining[0][0] < lead, 'Smith descent failed')
        else:
            diagonal.append(lead)
            remaining = hermite([row[1:] for row in remaining[1:]], size - 1, bound // lead)
    for first in range(len(diagonal)):
        for second in range(first + 1, len(diagonal)):
            upper, lower = diagonal[first], diagonal[second]
            common = gcd(upper, lower)
            diagonal[first], diagonal[second] = common, (upper // common) * lower
    need(prod(diagonal) == abs(determinant(matrix)), 'Smith index mismatch')
    return [value for value in diagonal if value > 1]


class Span:
    def __init__(self, prime):
        self.prime = prime
        self.pivots = {}

    def add(self, vector):
        row = [value % self.prime for value in vector]
        for index, value in enumerate(row):
            if not value:
                continue
            if index not in self.pivots:
                inverse = pow(value, -1, self.prime)
                self.pivots[index] = [(entry * inverse) % self.prime for entry in row]
                return True
            pivot = self.pivots[index]
            for col in range(index, len(row)):
                row[col] = (row[col] - value * pivot[col]) % self.prime
        return False


def rank_mod(rows, prime):
    space = Span(prime)
    return sum(space.add(row) for row in rows)


def inverse_rows(matrix):
    size = len(matrix)
    augmented = [[Fraction(entry) for entry in row + unit] for row, unit in zip(matrix, identity(size))]
    for col in range(size):
        pivot = next(index for index in range(col, size) if augmented[index][col])
        augmented[col], augmented[pivot] = augmented[pivot], augmented[col]
        scale = augmented[col][col]
        augmented[col] = [value / scale for value in augmented[col]]
        for row in range(size):
            if row != col and augmented[row][col]:
                scale = augmented[row][col]
                augmented[row] = [left - scale * right for left, right in zip(augmented[row], augmented[col])]
    return [row[size:] for row in augmented]
