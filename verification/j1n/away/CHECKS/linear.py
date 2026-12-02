"""Exact period lifts, integral determinants and elementary divisors."""

from math import gcd, prod
from pathlib import Path
from runpy import run_path

BASE = run_path(str(Path(__file__).with_name("farey.py")))
need, transpose = BASE["need"], BASE["transpose"]

def matmul(left,right):
    cols = transpose(right)
    return [[sum(first*second for first,second in zip(row,col)) for col in cols] for row in left]


def divide(value,by):
    result,remainder = divmod(value,by)
    need(remainder==0,'nonexact fraction-free division')
    return result


def periods(symbols,prime):
    compact,paths = symbols.scalar_prime(prime)
    size = len(compact)
    work = [left+right for left,right in zip(compact,paths)]
    previous = 1
    for idx in range(size-1):
        pivot = next((pos for pos in range(idx,size) if work[pos][idx]),None)
        need(pivot is not None,'singular compact operator')
        work[idx],work[pivot] = work[pivot],work[idx]
        base = work[idx]
        value = base[idx]
        for row in work[idx+1:]:
            entry = row[idx]
            row[idx+1:] = [divide(value*left-entry*right,previous) for left,right in zip(row[idx+1:],base[idx+1:])]
            row[idx] = 0
        previous = value
    denominator = abs(work[-1][size-1])
    need(denominator!=0,'singular terminal pivot')
    outputs = []
    for idx in reversed(range(size)):
        row = work[idx]
        vector = [denominator*entry for entry in row[size:]]
        for coeff,solved in zip(reversed(row[idx+1:size]),outputs):
            if coeff:
                vector = [entry-coeff*other for entry,other in zip(vector,solved)]
        outputs.append([divide(entry,row[idx]) for entry in vector])
    matrix = list(reversed(outputs))
    need(matmul(compact,matrix)==[[denominator*entry for entry in row] for row in paths],'period lift multiplication failed')
    divisor = gcd(denominator,*(entry for row in matrix for entry in row))
    return denominator//divisor,[[entry//divisor for entry in row] for row in matrix]

def factor(value):
    result = []
    trial = 2
    while trial*trial<=value:
        power = 0
        while value%trial==0:
            value //= trial
            power += 1
        if power:
            result.append((trial,power))
        trial += 1
    if value>1:
        result.append((value,1))
    return result


def local(matrix,denominator,prime):
    scalar,power = denominator,0
    while scalar%prime==0:
        scalar //= prime
        power += 1
    modulus = prime**power
    inverse = pow(scalar,-1,modulus)
    return power,[[value*inverse%modulus for value in row] for row in matrix]


def invariant_factors(matrix,denominator):
    common = gcd(denominator,*(value for row in matrix for value in row))
    matrix = [[value//common for value in row] for row in matrix]
    denominator //= common
    if denominator == 1:
        return []
    primes = factor(denominator)
    need(prod(prime**power for prime,power in primes)==denominator,'incomplete trial factorization')
    primary = []
    for prime,power in primes:
        _,entries = local(matrix,denominator,prime)
        vals,_,_ = BASE['diagonal'](entries,prime,power)
        primary.append(sorted(prime**(power-val) for val in vals))
    width = max(map(len,primary))
    return [prod(row) for row in zip(*([1]*(width-len(parts))+parts for parts in primary))]


def matrix_copy(matrix):
    return [row[:] for row in matrix]


def determinant_bareiss(matrix):
    if not matrix:
        return 1
    size = len(matrix)
    if any(len(row) != size for row in matrix):
        raise ValueError("determinant requires a square matrix")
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
                    raise ValueError("Bareiss division was not exact")
                reduced[row][column] = numerator // previous
        for row in range(pivot_index + 1, size):
            reduced[row][pivot_index] = 0
        previous = pivot
    return sign * reduced[-1][-1]


def swap_rows(matrix, first, second):
    if first != second:
        matrix[first], matrix[second] = matrix[second], matrix[first]
