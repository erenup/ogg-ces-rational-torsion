def fail(message):
    raise ValueError(message)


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


def matrix_copy(matrix):
    return [row[:] for row in matrix]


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


def swap_rows(matrix, first, second):
    if first != second:
        matrix[first], matrix[second] = matrix[second], matrix[first]
