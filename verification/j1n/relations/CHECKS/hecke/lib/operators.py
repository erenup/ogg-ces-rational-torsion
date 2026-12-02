"""Exact finite screening; run with python3 -I (also -O) from any directory."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import count, islice, product
from math import gcd, isqrt, prod
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
SURF = runpy.run_path(str(HERE / 'surface.py'))
OLD = runpy.run_path(str(HERE / 'cusp_periods.py'))
CERT, FAREY, need = (SURF[key] for key in ('CERT', 'FAREY', 'need'))
units, subgroups, Surface = (SURF[key] for key in ('units', 'subgroups', 'Surface'))
determinant = OLD['determinant_bareiss']
prime = FAREY['BASE']['is_prime']
transpose = FAREY['transpose']
def unit_normalizer(value, modulus):
    divisor = gcd(value, modulus)
    reduced = modulus // divisor
    unit = pow(value // divisor, -1, reduced)
    coprime = divisor
    while (common := gcd(coprime, reduced)) != 1:
        coprime //= common
    unit += reduced * ((1 - unit) * pow(reduced, -1, coprime) % coprime)
    need(gcd(unit, modulus) == 1 and unit * value % modulus == divisor % modulus,
         'nonunit Smith normalization')
    return unit, divisor


def smith_mod(rows, modulus):
    height = len(rows)
    width = len(rows[0]) if height else 0
    need(modulus > 0 and all(len(row) == width for row in rows), 'invalid Smith input')
    size = min(height, width)
    if modulus == 1:
        return [1] * size
    work = [[entry % modulus for entry in row] for row in rows]
    output = []
    for pivot in range(size):
        choice, best = None, modulus
        for ridx in range(pivot, height):
            for cidx in range(pivot, width):
                value = work[ridx][cidx]
                if value and (divisor := gcd(value, modulus)) < best:
                    choice, best = (ridx, cidx), divisor
                    if best == 1:
                        break
            if best == 1:
                break
        if choice is None:
            output.extend([modulus] * (size - pivot))
            break
        ridx, cidx = choice
        work[pivot], work[ridx] = work[ridx], work[pivot]
        if cidx != pivot:
            for row in work[pivot:]:
                row[pivot], row[cidx] = row[cidx], row[pivot]
        base = work[pivot]
        unit, divisor = unit_normalizer(base[pivot], modulus)
        base[pivot:] = [entry * unit % modulus for entry in base[pivot:]]
        while True:
            for row in work[pivot + 1:]:
                value = row[pivot]
                if not value:
                    continue
                if value % divisor:
                    common, first, second = OLD['extended_gcd'](divisor, value)
                    left, right = divisor // common, value // common
                    for idx in range(pivot, width):
                        top, bottom = base[idx], row[idx]
                        base[idx] = (first * top + second * bottom) % modulus
                        row[idx] = (left * bottom - right * top) % modulus
                    divisor = common
                else:
                    multiple = value // divisor
                    row[pivot:] = [(entry - multiple * other) % modulus
                                   for entry, other in zip(row[pivot:], base[pivot:])]
            column = next((idx for idx in range(pivot + 1, width) if base[idx] % divisor), None)
            if column is not None:
                value = base[column]
                common, first, second = OLD['extended_gcd'](divisor, value)
                left, right = divisor // common, value // common
                for row in work[pivot:]:
                    top, side = row[pivot], row[column]
                    row[pivot] = (first * top + second * side) % modulus
                    row[column] = (left * side - right * top) % modulus
                divisor = common
                continue
            base[pivot + 1:] = [0] * (width - pivot - 1)
            bad = (next((row for row in work[pivot + 1:] if any(entry % divisor for entry in row[pivot + 1:])), None)
                   if divisor > 1 else None)
            if bad is None:
                break
            base[pivot + 1:] = bad[pivot + 1:]
        need(base[pivot] == divisor and modulus % divisor == 0, 'Smith pivot not a divisor')
        output.append(divisor)
    need(len(output) == size and all(right % left == 0 for left, right in zip(output, output[1:])),
         'Smith invariant-factor chain')
    return output


def image(rows, modulus):
    common = gcd(modulus, *(gcd(*row) for row in rows))
    reduced = modulus // common
    if reduced == 1:
        return []
    values = smith_mod([[entry // common for entry in row] for row in rows], reduced)
    return [reduced // divisor for divisor in reversed(values) if divisor < reduced]


def divisible(total, divisor):
    value, rem = divmod(total, divisor)
    need(rem == 0, 'nonintegral group index')
    return value


def action(matrix, columns, modulus):
    vectors = transpose(columns)
    output = []
    for row in matrix:
        sparse = [(idx, value) for idx, value in enumerate(row) if value]
        output.append([sum(value * vector[idx] for idx, value in sparse) % modulus for vector in vectors])
    return output


def power_mod_test():
    for modulus in (4, 6, 12, 30):
        for rows in ([[6, 10], [15, 0]], [[2, 3], [0, 6], [4, 0]], [[4, 0, 2], [0, 6, 3]],
                     [[0, 0], [0, 0]], [[1, 9], [16, 3]], [[2, 0], [0, 3]], [[4, 0], [0, 6]]):
            pivots = smith_mod(rows, modulus)
            rank = len(rows[0])
            direct = {tuple(sum(first * second for first, second in zip(row, vector)) % modulus for row in rows)
                      for vector in product(range(modulus), repeat=rank)}
            need(prod(modulus // pivot for pivot in pivots) == len(direct), 'Smith versus exhaustive image')
            for divisor in range(2, modulus + 1):
                if modulus % divisor == 0:
                    count_direct = sum(all((divisor * entry) % modulus == 0 for entry in point) for point in direct)
                    need(count_direct == prod(gcd(divisor, modulus // pivot) for pivot in pivots),
                         'Smith versus exhaustive torsion layers')


def orbit_matrix(raw, orbits):
    return [[sum(row[idx] for idx in orbit) for orbit in orbits[1:]] for row in raw]


def upper_operator(surface, test_prime, mutation=''):
    maps = [(*element, 1) for element in FAREY['heilbronn'](test_prime)]
    maps += [(test_prime, 0, 0, test_prime, -test_prime if mutation == 'diamond' else -1),
             (1, 0, 0, 1, -1 if mutation == 'diamond' else -test_prime)]
    scalars = {top: coefficient for top, side, lower, bottom, coefficient in maps
               if side == lower == 0 and top == bottom}
    need(scalars == {1: -test_prime, test_prime: -1}, 'good-prime scalar correspondence normalization')
    return CERT['operator'](surface, maps)


def reduction_order(surface, test_prime, operator, mutation=''):
    value = abs(determinant(operator)) + int(mutation == 'count')
    order = isqrt(value)
    need(order > 0 and order ** 2 == value, 'Frobenius determinant is not a square')
    return order
