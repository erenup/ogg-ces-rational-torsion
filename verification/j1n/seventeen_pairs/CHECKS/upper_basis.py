"""Compact torsion coordinates for the native row (M,N)=(3,18)."""

from hashlib import sha256
from itertools import product
from math import gcd, lcm
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PUSH = run_path(str(HERE / 'push.py'))


ROWS = PUSH['ROWS']
SYMBOLS, CERT, RED, FAREY, need = (PUSH[key] for key in ('SYMBOLS', 'CERT', 'RED', 'FAREY', 'need'))


compose = RED['compose']
transpose = FAREY['transpose']
MODULUS, POWER = 3 ** 5, 5


def identity(size):
    return [[int(row == column) for column in range(size)] for row in range(size)]


def zero(matrix):
    return not any(map(any, matrix))


def column(values):
    return [[value % MODULUS] for value in values]


def add_matrices(left, right, scale=1):
    return [[(first + scale * second) % MODULUS for first, second in zip(row, other)]
            for row, other in zip(left, right)]


def membership(annihilator, values):
    return zero(compose(annihilator, column(values), MODULUS))


def expect_reject(label, operation, message):
    try:
        operation()
    except ValueError as error:
        need(str(error) == message, 'wrong negative-control message: ' + str(error))
    else:
        raise ValueError('accepted negative control: ' + label)
    print('  REJECT ' + label, flush=True)


def upper_plane(source, source_geom, source_native, deck):
    curve, geom, native, rational, conjugation, stack = PUSH['source'](18)
    need(curve.genus == 10 and geom == source_geom and native == source_native,
         'PUSH source differs')
    size = 2 * curve.genus
    unit = identity(size)
    trace = add_matrices(unit, conjugation, 1)
    trace_test = PUSH['multiply'](PUSH['annihilator'](rational), trace)
    PUSH['kernel'](stack, native, 81)
    stack += trace_test
    PUSH['kernel'](stack, native, 27)
    marking, marking_cusps = PUSH['path_action'](curve, (3, 1, 0, 3))
    need(compose(marking, geom, MODULUS) == [
        [(row[index] - row[marking_cusps[0]]) % MODULUS for index in marking_cusps]
        for row in geom], 'wrong marked cusp map')
    need(CERT['matmul'](marking, CERT['matmul'](marking, marking)) == unit,
         'marked map is not cubic')
    need(zero(compose(PUSH['annihilator'](native), compose(marking, native, MODULUS), MODULUS)),
         'marked map loses native cusps')
    stack += PUSH['multiply'](trace_test, marking)
    upper = PUSH['kernel'](stack, native, 9)
    need(PUSH['size'](upper) == 9 * PUSH['size'](native), 'wrong upper index')
    v1 = tuple(27 * value % MODULUS for value in
               (1, 7, 7, 4, 1, 8, 8, 4, 5, 1, 7, 8, 2, 2, 3, 1, 0, 0, 0, 0))
    v2 = tuple(81 * value % MODULUS for value in
               (1, 0, 0, 0, 0, 1, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0))
    upper_ann = PUSH['annihilator'](transpose(upper))
    need(membership(upper_ann, v1) and membership(upper_ann, v2), 'canonical vectors outside upper group')
    points = {(first, second): tuple((first * left + second * right) % MODULUS
                                     for left, right in zip(v1, v2))
              for first, second in product(range(3), repeat=2)}
    cusp_ann = PUSH['annihilator'](native)
    geometric_ann = PUSH['annihilator'](geom)
    syndromes = [compose(cusp_ann, column(point), MODULUS) for point in points.values()]
    need(len({tuple(entry[0] for entry in syndrome) for syndrome in syndromes}) == 9,
         'canonical vectors do not exhaust upper quotient')
    need(all((not zero(compose(geometric_ann, column(point), MODULUS))) == any(key)
             for key, point in points.items()), 'geometric cusp classification')
    need(zero(compose(cusp_ann, compose(deck, native, MODULUS), MODULUS)),
         'deck does not preserve C')
    print('  upper/C=(Z/3)^2 with canonical v1,v2; all eight nonzero classes lie outside A_X', flush=True)
    return curve, native, points, cusp_ann, upper_ann, v1, v2
