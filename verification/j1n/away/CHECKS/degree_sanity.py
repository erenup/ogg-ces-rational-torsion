"""Compute the effective geometric and coefficient degrees in the two binary examples."""

from itertools import product
from math import gcd
from sys import argv


def need(condition, message):
    if not condition:
        raise ValueError(message)


def phi(modulus):
    return sum(gcd(unit, modulus) == 1 for unit in range(modulus))


def report(level, mutation):
    prime, conductor, mark = 7, 7, 1
    tame, depth = level, 0
    while tame % prime == 0:
        tame //= prime
        depth += 1
    smaller = conductor // prime
    need(depth == 1 and conductor == prime, 'these examples use the first cyclotomic layer')
    matrices = {matrix for matrix in product(range(prime), repeat=4)
                if (matrix[0] * matrix[3] - matrix[1] * matrix[2]) % prime == 1}
    triangular = {matrix for matrix in matrices if matrix[2] == 0}
    unipotent = {matrix for matrix in triangular if matrix[0] == 1}
    def representative(matrix):
        opposite = tuple(-entry % prime for entry in matrix)
        return min(matrix, opposite) if 2 % tame == 0 else matrix
    borel = len({representative(matrix) for matrix in triangular})
    upper = len({representative(matrix) for matrix in unipotent})
    signs = 1 + int(2 % tame == 0)
    field = phi(conductor) // phi(smaller)
    need(len(matrices) == (prime + 1) * len(triangular) and borel * signs == len(triangular), 'one common sign must respect the tame marking')
    if mutation == 'unsigned':
        need(len(triangular) == borel, 'literal Borel order is not the effective degree')
    need(borel % upper == 0 and (borel // upper) * signs == prime - 1, 'diamond quotient after the common sign')
    lifts = [unit for unit in range(prime ** 2) if unit % prime == 1]
    last_layer = sum((diag1 + diag2) % prime == 0 for diag1, upper_digit, lower_digit, diag2 in product(range(prime), repeat=4))
    degrees = {
        'mixed-cover': len(lifts), 'field-trace': field, 'local-inertia-quotient': field,
        'next-geometric-layer': last_layer, 'next-field-layer': phi(prime ** 2) // field,
        'Fourier-denominator(depths 1,1)': prime ** 2,
        'Iwahori-cover': borel, 'diamond-cover': borel // upper,
        'full-to-one': upper, 'field F_e/K': phi(smaller * prime ** depth) // phi(conductor), 'final marked cover': mark,
    }
    print('N M d ell', level, conductor, mark, 2, '; tame', tame, f'; [F:Q]={phi(smaller)}, [K:Q]=', phi(conductor),
          '; mixed source level', tame * prime ** 2)
    for label, degree in degrees.items():
        print(f'  {label}: {degree} ({"even" if degree % 2 == 0 else "odd"})')
    print('  all positive depths s: field/inertia', field, '* 7^(s-1); Iwahori', borel, '* 7^(3(s-1)); mixed and Fourier degrees are powers of 7')
    print('  not inverted on torsion: index of Borel in full group', len(matrices) // len(triangular))


if __name__ == '__main__':
    try:
        need(argv[1:] in ([], ['unsigned']), 'unknown degree mutation')
        for level in (14, 28):
            report(level, argv[1] if len(argv) == 2 else '')
    except ValueError as error:
        print('REFUSED:', error)
        raise SystemExit(2)
