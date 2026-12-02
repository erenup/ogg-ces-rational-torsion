"""H^1(Gamma, units) via the integral coboundary lattice, not fixed/stable counts."""

from argparse import ArgumentParser
from math import gcd, prod
from pathlib import Path
from runpy import run_path


SF = run_path(str(Path(__file__).with_name('principal.py')))
need = SF['need']


def bezout(first, second):
    old, current, left, other = first, second, 1, 0
    while current:
        quotient, remainder = divmod(old, current)
        old, current, left, other = current, remainder, other, left - quotient * other
    right = (old - left * first) // second
    need(old == gcd(first, second) and left * first + right * second == old, 'Bezout identity')
    return old, left, right


def period_dual(modulus, rows):
    size = len(rows[0])
    basis = [[modulus * int(index == col) for col in range(size)] for index in range(size)]
    for original in rows:
        residual = [entry % modulus for entry in original]
        for index in range(size):
            pivot = basis[index]
            div, rem = divmod(residual[index], pivot[index])
            if div:
                residual = [entry - div * val for entry, val in zip(residual, pivot)]
            if rem:
                common, left, right = bezout(pivot[index], rem)
                basis[index] = [left * entry + right * val for entry, val in zip(pivot, residual)]
                residual = [pivot[index] // common * entry - rem // common * val for entry, val in zip(residual, pivot)]
                for col in range(index + 1, size):
                    mult = basis[index][col] // basis[col][col]
                    if mult:
                        basis[index] = [entry - mult * val for entry, val in zip(basis[index], basis[col])]
        need(not any(residual), 'not all rows cleared')
    return basis


def principal_basis(modulus, rows):
    dual = period_dual(modulus, rows)
    size = len(dual)
    basis = [[0] * size for _ in dual]
    for index in reversed(range(size)):
        for col in range(index, size):
            rhs = modulus * int(index == col) - sum(dual[index][pos] * basis[pos][col] for pos in range(index + 1, size))
            basis[index][col], rem = divmod(rhs, dual[index][index])
            need(not rem, 'nonintegral principal basis')
    columns = list(zip(*basis))
    need(all(not sum(entry * val for entry, val in zip(row, col)) % modulus for row in rows for col in columns),
         'congruence basis not principal')
    return dual, basis


def coboundary(dual, basis, modulus, perms):
    size = len(basis)
    result = []
    for perm in perms:
        need(perm[0] == 0 and sorted(perm) == list(range(size + 1)), 'not an action on cusp differences')
        moved = [None] * size
        for index, target in enumerate(perm[1:]):
            moved[target - 1] = basis[index]
        cols = list(zip(*moved))
        for index, row in enumerate(dual):
            action = [divmod(sum(entry * val for entry, val in zip(row, col)), modulus) for col in cols]
            need(all(rem == 0 for _, rem in action), 'Galois action does not preserve P')
            result.append([entry - int(index == col) for col, (entry, _) in enumerate(action)])
    return result


def result(modulus, rows, perms, order):
    size = len(rows[0])
    orbits = SF['orbits_of'](perms, size)
    rank = size - len(orbits)
    dual, basis = principal_basis(modulus, rows)
    matrix = coboundary(dual, basis, modulus, perms)
    primary = []
    for prime in SF['prime_divisors'](order):
        bound, residual = 1, order
        while residual % prime == 0:
            bound += 1
            residual //= prime
        exponents, _, _ = SF['FAREY']['diagonal'](matrix, prime, bound)
        need(len(exponents) == rank, 'rank below the full rational rank at precision above the transfer exponent')
        primary.append((prime, [prime**entry for entry in exponents if entry]))
    return prod(row[idx] for idx, row in enumerate(basis)), rank, primary


def controls():
    from itertools import product
    for modulus in (4, 6, 9, 12):
        rows = [[2, 3, 1], [1, -1, 2], [3, 1, 0]]
        _, basis = principal_basis(modulus, rows)
        brute = set(tuple(sum(val * digit for val, digit in zip(row, vec)) % modulus for row in rows)
                    for vec in product(range(modulus), repeat=3))
        need(len(brute) == prod(row[col] for col, row in enumerate(basis)), 'non-saturated principal basis')
    print('PASS principal basis index against four exhaustive congruence kernels')
    index, rank, primary = result(4, [[1, -1]], [[0, 2, 1]], 2)
    need((index, rank, primary) == (4, 1, [(2, [2])]), 'planted H1 should be cyclic of order two')
    print('PLANTED H1(Gamma,units)=C2 via torsion in the coboundary cokernel')
    try:
        result(4, [[1, 2]], [[0, 2, 1]], 2)
    except ValueError as error:
        need(str(error) == 'Galois action does not preserve P', 'wrong negative control rejection')
        print('REJECT', error)
    else:
        raise ValueError('accepted invalid lattice action')


def report(level, generators):
    surface = SF['Surface'](level, generators)
    denom, rows, _ = SF['sections'](surface)
    index, rank, primary = result(denom, rows, surface.permutations(), len(SF['units'](level)))
    print(level, ','.join(map(str, generators)) or '-', len(surface.cusps) - 1, index, rank,
          ';'.join(str(prime) + ':' + (','.join(map(str, factors)) or '1') for prime, factors in primary),
          sep='\t', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--controls', action='store_true')
    group.add_argument('--row', nargs='+', type=int)
    args = parser.parse_args()
    if args.controls:
        controls()
    else:
        print('N\tH_plus_sign\trank_P\tindex_P\trank_coboundaries\tp:H1_elementary_divisors')
        for level, generators in ([(args.row[0], tuple(args.row[1:]))] if args.row else
                                  [(11, ()), (80, (3, 13)), (85, (3,)), (133, (2,)), (195, (2, 7))]):
            report(level, generators)
