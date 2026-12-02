"""Geometric cuspidality of rational open Picard classes; exact integer periods."""

import argparse
import hashlib
import json
import runpy
from collections import deque
from math import gcd
from pathlib import Path


SIGNED = Path(__file__).resolve().parent.parent
IDENTITY = (1, 0, 0, 1)
INVERSION = (0, -1, 1, 0)
TRANSLATION = (1, 1, 0, 1)
LEVELS = (80, 85, 133, 160, 170)


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def pinned(name, digest):
    path = SIGNED / name
    need(hashlib.sha256(path.read_bytes()).hexdigest() == digest, 'signed input digest: ' + name)
    return path



def transversal(level, group):
    where = {}
    matrices = []
    moves = []

    def enter(matrix):
        lower, bottom = matrix[2] % level, matrix[3] % level
        if (lower, bottom) not in where:
            index = len(matrices)
            matrices.append(matrix)
            for unit in group:
                key = (unit * lower % level, unit * bottom % level)
                need(key not in where, 'bottom row stabilizer')
                where[key] = index
        return where[lower, bottom]

    enter(IDENTITY)
    for current in matrices:
        moves.append(tuple(enter(multiply(current, step)) for step in (INVERSION, TRANSLATION)))
    primitive = sum(gcd(lower, bottom, level) == 1 for lower in range(level) for bottom in range(level))
    need(len(where) == primitive == len(group) * len(matrices), 'coset index')
    return matrices, moves, where


def siegel_edges(level, group, matrices, where, mutation):
    names, slots = [], {}
    for left in range(level):
        divisor = gcd(left, level)
        for right in range(divisor):
            if (not left and not right) or (left, right) in slots:
                continue
            orbit = {(pow(unit, -1, level) * left % level, unit * right % divisor) for unit in group}
            need(orbit.isdisjoint(slots), 'Siegel orbit overlap')
            slots.update(dict.fromkeys(orbit, len(names)))
            names.append((left, right))
    labels = [(left, right, slots[left, right % gcd(left, level)])
              for left in range(level) for right in range(level) if left or right]
    permutation = {}
    assigned = set()
    for unit in range(1, level):
        if gcd(unit, level) != 1 or unit in assigned:
            continue
        assigned.update(unit * entry % level for entry in group)
        reciprocal = pow(unit, -1, level)
        perm = [slots[reciprocal * left % level, unit * right % gcd(left, level)] for left, right in names]
        need(sorted(perm) == list(range(len(names))), 'diamond column permutation')
        permutation[unit] = perm
    bernoulli = [level**2 + 6 * value * (value - level) for value in range(level)]
    saw = [0] + [2 * value - level for value in range(1, level)]
    turns, shifts = [None] * len(matrices), [None] * len(matrices)
    for pos, matrix in enumerate(matrices):
        if turns[pos] is not None:
            continue
        top, side, lower, bottom = (entry % level for entry in matrix)
        turn, shift = [0] * len(names), [0] * len(names)
        for left, right, index in labels:
            vertical = (left * top + right * lower) % level
            horizontal = (left * side + right * bottom) % level
            turn[index] -= 3 * saw[vertical] * saw[horizontal]
            shift[index] += bernoulli[vertical]
        for unit, perm in permutation.items():
            dest = where[unit * lower % level, unit * bottom % level]
            need(turns[dest] is None, 'overlapping Gamma0 fibres')
            turns[dest] = [turn[index] for index in perm]
            shifts[dest] = [shift[index] for index in perm]
    if mutation == 'edge':
        turns[0][0] += 1
    return turns, shifts


def orbit_cycles(permutation):
    unused = set(range(len(permutation)))
    for start in range(len(permutation)):
        if start in unused:
            cycle, pos = [], start
            while pos in unused:
                unused.remove(pos)
                cycle.append(pos)
                pos = permutation[pos]
            need(pos == start, 'not a permutation cycle')
            yield cycle


def cusp_pivots(rows):
    need(all(not sum(column) for column in zip(*rows)), 'nonzero geometric divisor degree')
    basis, chosen = [], []
    for index, column in enumerate(zip(*rows)):
        vector = list(column)
        for pivot, old in basis:
            factor = vector[pivot] % 65537
            if factor:
                vector = [(entry - factor * value) % 65537 for entry, value in zip(vector, old)]
        pivot = next((pos for pos, entry in enumerate(vector) if entry % 65537), None)
        if pivot is not None:
            unit = pow(vector[pivot], -1, 65537)
            basis.append((pivot, [unit * entry % 65537 for entry in vector]))
            chosen.append(index)
    need(len(chosen) == len(rows) - 1, 'incomplete geometric cusp span')
    return chosen


def residual_character(answer, record, mutation):
    if mutation == 'inside':
        record = None
    if record is None:
        vector = tuple((unit, 1) for unit in answer.group)
        total = len(vector)
        signs = dict.fromkeys(answer.group, 0)
    else:
        total, square, mask = record
        vector = answer.lift_moments(total, square)
        signs = answer.cocycle(vector, mask ^ answer.mask(vector))
        need(signs is not None and answer.phases_trivial(vector, signs), 'open cocycle/inertia')
    level = answer.level
    linear = sum(label * weight for label, weight in vector)
    quadratic = sum(label**2 * weight for label, weight in vector)

    def character(matrix):
        top, side, lower, bottom = matrix
        need(lower % level == 0 and fold(top, level) in signs, 'Schreier matrix outside Gamma_H')
        floor_sum = sum((top * label // level) * weight for label, weight in vector)
        eta = eta_code((top, level * side, lower // level, bottom))
        phase = level * eta * total + 6 * top * side * quadratic - 6 * level * side * linear + 6 * level * floor_sum
        if mutation == 'unsigned':
            return -phase % (12 * level)
        return (6 * level * signs[fold(top, level)] - phase) % (12 * level)

    need(character(IDENTITY) == character((-1, 0, 0, -1)) == 0, 'ineffective central element')
    return character


def geometric_cycles(answer, records, mutation):
    level = answer.level
    group = set(answer.group) | {(-unit) % level for unit in answer.group}
    matrices, moves, where = transversal(level, group)
    turns, shifts = siegel_edges(level, group, matrices, where, mutation)
    sym, trans = map(list, zip(*moves))
    rotation = [trans[dest] for dest in sym]
    parabolics = list(orbit_cycles(trans))
    cusp_orders = []
    for cycle in parabolics:
        first = shifts[cycle[0]]
        need(all(shifts[pos] == first for pos in cycle), 'varying cusp orders')
        cusp_orders.append([len(cycle) * entry for entry in first])
    chosen = cusp_pivots(cusp_orders)
    modulus = 12 * level
    characters = [residual_character(answer, record, mutation) for record in records]
    reverse = list(map(inverse, matrices))
    syms, rots = [], []
    rotation_step = multiply(INVERSION, TRANSLATION)
    for pos, matrix in enumerate(matrices):
        sym_loop = multiply(multiply(matrix, INVERSION), reverse[sym[pos]])
        tra_loop = multiply(multiply(matrix, TRANSLATION), reverse[trans[pos]])
        rot_loop = multiply(multiply(matrix, rotation_step), reverse[rotation[pos]])
        syms.append([turns[pos][slot] for slot in chosen] + [char(sym_loop) for char in characters])
        rots.append([turns[pos][slot] + shifts[sym[pos]][slot] for slot in chosen] +
                    [char(rot_loop) for char in characters])
        if pos < 3:
            for char in characters:
                need(char(multiply(sym_loop, tra_loop)) == (char(sym_loop) + char(tra_loop)) % modulus,
                     'residual character product')
    graph = [[] for _ in matrices]
    edges = []
    elliptics = []
    for permutation, rows, order in ((sym, syms, 2), (rotation, rots, 3)):
        fixed = 0
        for cycle in orbit_cycles(permutation):
            need(len(cycle) in (1, order), 'wrong elliptic order')
            sums = list(map(sum, zip(*(rows[pos] for pos in cycle))))
            need(not any(sums[:len(chosen)]) and not any(value % modulus for value in sums[len(chosen):]),
                 'Schreier relation or elliptic residual')
            fixed += len(cycle) == 1
            for pos in cycle[:-1]:
                dest = permutation[pos]
                index = len(edges)
                edges.append((pos, dest, rows[pos]))
                graph[pos].append((dest, index, 1))
                graph[dest].append((pos, index, -1))
        elliptics.append(fixed)
    need(tuple(elliptics) == tuple(sum(item[-1] == order for item in answer.elliptics) for order in (2, 3)),
         'independent elliptic counts')
    tree = set()
    weights = {0: [0] * (len(chosen) + len(characters))}
    queue = deque([0])
    while queue:
        pos = queue.popleft()
        for dest, index, direction in graph[pos]:
            if dest not in weights:
                tree.add(index)
                weights[dest] = [left + direction * right for left, right in zip(weights[pos], edges[index][2])]
                queue.append(dest)
    need(len(weights) == len(matrices), 'disconnected Schreier graph')
    periods = [[left + middle - right for left, middle, right in zip(weights[pos], row, weights[dest])]
               for index, (pos, dest, row) in enumerate(edges) if index not in tree]
    genus_twice = len(periods) + 1 - len(parabolics)
    need(genus_twice >= 0 and genus_twice % 2 == 0 and
         6 * genus_twice == 12 + len(matrices) - 3 * elliptics[0] - 4 * elliptics[1] - 6 * len(parabolics),
         'Euler characteristic')
    info = (len(matrices), len(parabolics), *elliptics, len(periods), len(turns[0]), len(chosen))
    columns = list(zip(*periods))
    return info, columns[:len(chosen)], columns[len(chosen):]


def saturated_basis(columns, prime):
    basis = []
    for column in columns:
        vector = list(column)
        while True:
            for pivot, inverse_entry, previous in basis:
                factor = vector[pivot] * inverse_entry % prime
                if factor:
                    vector = [entry - factor * other for entry, other in zip(vector, previous)]
            pivot = next((pos for pos, entry in enumerate(vector) if entry % prime), None)
            if pivot is not None:
                basis.append((pivot, pow(vector[pivot], -1, prime), vector))
                break
            need(any(vector), 'dependent winding columns')
            vector = [entry // prime for entry in vector]
    return basis


def member_digits(target, basis, prime, depth):
    vector = list(target)
    solution = [0] * len(basis)
    for power in range(depth):
        for pos, (pivot, inverse_entry, previous) in enumerate(basis):
            digit = vector[pivot] * inverse_entry % prime
            if digit:
                solution[pos] += digit * prime**power
                vector = [entry - digit * other for entry, other in zip(vector, previous)]
        bad = next((pos for pos, entry in enumerate(vector) if entry % prime), None)
        if bad is not None:
            return power + 1, bad
        vector = [entry // prime for entry in vector]
    modulus = prime**depth
    reconstructed = [0] * len(target)
    for coefficient, (_, _, column) in zip(solution, basis):
        if coefficient:
            reconstructed = [(entry + coefficient * other) % modulus for entry, other in zip(reconstructed, column)]
    need(all((left - right) % modulus == 0 for left, right in zip(reconstructed, target)), 'false modular lift')
    return None


def separator(target, basis, columns, prime, failure):
    depth, bad = failure
    modulus = prime**depth
    pivots = [pivot for pivot, _, _ in basis]
    need(bad not in pivots, 'failed digit on a pivot')
    system = [[column[pivot] % modulus for pivot in pivots] + [-column[bad] % modulus]
              for _, _, column in basis]
    for pos in range(len(basis)):
        row = next((index for index in range(pos, len(basis)) if system[index][pos] % prime), None)
        need(row is not None, 'singular saturated pivot minor')
        system[pos], system[row] = system[row], system[pos]
        unit = pow(system[pos][pos], -1, modulus)
        system[pos] = [unit * entry % modulus for entry in system[pos]]
        for index, previous in enumerate(system):
            if index != pos and previous[pos]:
                system[index] = [(entry - previous[pos] * other) % modulus
                                 for entry, other in zip(previous, system[pos])]
    terms = sorted([(bad, 1)] + [(pivot, row[-1]) for pivot, row in zip(pivots, system) if row[-1]])

    def evaluate(vector):
        return sum(weight * vector[index] for index, weight in terms) % modulus

    need(all(not evaluate(vector) for _, _, vector in basis) and all(not evaluate(vector) for vector in columns),
         'separator does not annihilate geometric windings')
    value = evaluate(target)
    need(value and value % (prime**(depth - 1)) == 0, 'separator misses the failed digit')
    return f'{modulus}: ' + ' '.join(f'{index}:{weight}' for index, weight in terms) + f' => {value}'


def test_row(row, mutation):
    level, generators = row['level'], row['generators']
    answer = RelativePicard(level, generators)
    degree, = row['quotient']
    records = [tuple(item['class']) for item in row['classes'] if any(item['class'])]
    need(tuple(generators) == answer.generators and tuple(row['deck_group']) == answer.group and
         answer.accepted == set(records) | {answer.zero} and answer.elementary_divisors() == [degree],
         'bound table versus actual unit cocycles')
    calibration = level == 195 and generators == [8, 14]
    if calibration:
        need(generators == [8, 14] and records == [(0, 0, 2)] and answer.cosets[0, 0, 1] == answer.zero,
             'calibration signs')
        records.append((0, 0, 1))
    info, columns, targets = geometric_cycles(answer, records + [None], mutation)
    message = (f'N={level} H={",".join(map(str, generators))} cosets={info[0]} cusps={info[1]} '
               f'elliptic={info[2]},{info[3]} cycles={info[4]} products={info[5]} rank={info[6]}')
    print(message)
    cache, results = {}, []
    for record, target in zip(records + [None], targets):
        divisor = gcd(12 * level, *target)
        denominator = 12 * level // divisor
        target = [entry // divisor % denominator for entry in target]
        failures, certificates = [], []
        for prime, depth in prime_powers(denominator).items():
            if prime not in cache:
                cache[prime] = saturated_basis(columns, prime)
            basis = cache[prime]
            failure = member_digits(target, basis, prime, depth)
            if failure is not None:
                failures.append((prime, *failure))
                certificates.append(separator(target, basis, columns, prime, failure))
            need(member_digits([degree * entry for entry in target], basis, prime, depth) is None,
                 'the quotient order must make the class geometrically cuspidal')
        if record is None:
            need(not failures, 'invariant Yang orbit must give a geometric eigen-unit')
            print(f'  positive control: invariant orbit of 1, character_order={denominator}, all_cusps=True')
        else:
            results.append(not failures)
            print(f'  record={record} character_order={denominator} all_cusps={not failures} '
                  f'failed_prime_digit_cycle={failures}')
            for certificate in certificates:
                print('    separator mod ' + certificate)
    if calibration:
        need(results == [False, True], '195 outside/inside calibration')
    else:
        need(results and not any(results), 'a nonzero class is not separated from the geometric cusps')
    return results


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--level', type=int, choices=LEVELS + (195,))
    parser.add_argument('--mutate', choices=('edge', 'unsigned', 'inside'))
    options = parser.parse_args()
    need(options.mutate in (None, 'inside') or options.level == 195, 'use the calibration level for mutations')
    need(options.mutate != 'inside' or options.level in LEVELS, 'use a target level for the inside mutation')
    table = json.loads(pinned('table.out', 'aa69d5eef9609521d513c7bf7ff00635c4ac543942dee8cd7bb94be017ea59a3').read_text())
    rows = [row for row in table['rows'] if row['level'] in LEVELS or
            (row['level'] == 195 and row['generators'] == [8, 14])]
    need([sum(row['level'] == level for row in rows) for level in LEVELS + (195,)] == [1, 2, 4, 2, 2, 1], 'row coverage')
    for prime in (2, 3):
        basis = saturated_basis([(prime**3, prime**3, 0)], prime)
        need(member_digits([1, 1, 0], basis, prime, 2) is None and
             member_digits([1, 1, prime], basis, prime, 2) == (2, 2), 'nonsaturated and higher-digit controls')
    results = [test_row(row, options.mutate) for row in rows if options.level in (None, row['level'])]
    print(f'PASS rows={len(results)} (195, when included, is the outside/inside control)')


def main():
    try:
        run()
    except ValueError as error:
        print(f'CONTROLLED REFUSAL: {error}')
        return 1
    return 0


try:
    source = runpy.run_path(pinned('formula.py', '9ab1d747b610b735575cfc09a30d4f274bee93bfeb0307d0d7af04d0b282ddb7'))
    multiply, inverse, eta_code = (source[name] for name in ('multiply', 'inverse', 'eta_code'))
    fold, prime_powers, RelativePicard = (source[name] for name in ('fold', 'prime_powers', 'RelativePicard'))
    if __name__ == '__main__':
        raise SystemExit(main())
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
