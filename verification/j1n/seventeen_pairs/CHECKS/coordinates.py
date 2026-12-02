"""Recover the two divisor classes from their defining compact coordinates."""

from fractions import Fraction
from math import gcd
from pathlib import Path
from runpy import run_path


LIB = Path(__file__).resolve().parent
GENERIC = run_path(str(LIB / 'deferred.py'))['Deferred']('surface.py')
VECTORS = ((1, 7, 7, 4, 1, 8, 8, 4, 5, 1, 7, 8, 2, 2, 3, 1, 0, 0, 0, 0),
           (3, 0, 0, 0, 0, 3, 6, 0, 3, 0, 6, 3, 0, 0, 0, 0, 3, 0, 0, 0))


def need(condition, message):
    if not condition:
        raise ValueError(message)


def primitive(numerator, denominator):
    divisor = gcd(numerator, denominator)
    need(divisor != 0, 'zero column')
    return numerator // divisor, denominator // divisor


def lift(cusp, level):
    top, down = cusp
    if cusp == (1, 0):
        return 1, 0
    down = down or level
    step = gcd(down, level)
    while gcd(top, down) != 1:
        top += step
    return top, down


def integral(symbols, numerator, denominator):
    if denominator == 0:
        return 0
    value = Fraction(numerator, denominator)
    numerator, denominator = value.numerator, value.denominator
    older, last = (0, 1), (1, 0)
    result = 0
    while denominator:
        quotient, left = divmod(numerator, denominator)
        point = tuple(quotient * recent + old for recent, old in zip(last, older))
        sign = point[0] * last[1] - point[1] * last[0]
        need(abs(sign) == 1, 'non-Farey neighbours')
        result += symbols.raw[(sign * point[1] % symbols.level) * symbols.level + last[1] % symbols.level]
        older, last = last, point
        numerator, denominator = denominator, left
    return result


def translation(symbols):
    columns = []
    for pair in symbols.pairs:
        top, down = GENERIC['FAREY']['BASE']['representative_with_bottom_row'](pair, symbols.level)
        ends = [integral(symbols, 3 * num + den, 3 * den) for num, den in zip(top, down)]
        columns.append(ends[0] - ends[1])
    symbols.verify_relations(columns)
    edges = [columns[index] for index in symbols.chords]
    paths = [0] * len(symbols.cusps)
    for child, parent, edge, sign in symbols.tree[1:]:
        paths[child] = paths[parent] + sign * edges[edge]
    cycles = [edges[edge] + paths[symbols.endpoints[symbols.chords[edge]][0]] -
              paths[symbols.endpoints[symbols.chords[edge]][1]] for edge in symbols.absolute]
    compact, boundary = symbols.split(cycles)
    need(not any(map(any, boundary)), 'not compact')
    return list(zip(*compact))


def act(matrix, vector):
    return tuple(sum(left * right for left, right in zip(row, vector)) for row in matrix)


def signed_mod(value, modulus):
    return (value + modulus // 2) % modulus - modulus // 2


def solve_nine(columns, target):
    size = len(columns)
    pivots = {}
    pending = [(list(col), [int(idx == slot) for idx in range(size)]) for slot, col in enumerate(columns)]
    for scale in (1, 3):
        saves = []
        for values, coefficients in pending:
            for index, (pivot, coords, divisor) in pivots.items():
                need(values[index] % divisor == 0, 'bad elimination')
                factor = values[index] // divisor
                values = [(one - factor * other) % 9 for one, other in zip(values, pivot)]
                coefficients = [(one - factor * other) % 9 for one, other in zip(coefficients, coords)]
            position = next((idx for idx, value in enumerate(values) if value % (3 * scale)), None)
            if position is None:
                saves.append((values, coefficients))
                continue
            factor = pow(values[position] // scale, -1, 9 // scale)
            pivots[position] = ([value * factor % 9 for value in values],
                                [value * factor % 9 for value in coefficients], scale)
        pending = saves
    result = [0] * size
    work = list(target)
    for index, (pivot, coords, divisor) in pivots.items():
        need(work[index] % divisor == 0, 'not in span')
        factor = work[index] // divisor
        work = [(one - factor * other) % 9 for one, other in zip(work, pivot)]
        result = [one + factor * other for one, other in zip(result, coords)]
    need(not any(work), 'missed span')
    return [signed_mod(value, 9) for value in result]


def obtain(control_check=None):
    source = GENERIC['Surface'](54, (1, 17, 19, 35, 37, 53))
    target = GENERIC['Surface'](18, (1, 17))
    source_orbits = source.orbits(3)[0]
    target_orbits = target.orbits(3)[0]
    deck = translation(source)
    periods = GENERIC['CERT']['periods']
    den, paths = periods(source, 109)
    need((den, paths) == periods(source, 163), 'source Hecke inversions disagree')
    need(den == 189 and source.genus == 10 and target.genus == 2, 'geometry/denominator')
    columns = list(zip(*[[0] + row for row in paths]))
    orbit_raw = [tuple(sum(row) for row in zip(*(columns[idx] for idx in orbit))) for orbit in source_orbits[1:]]
    need(gcd(den, *(value for col in orbit_raw for value in col)) == 3, 'stable exponent not 63')
    orbit_columns = [tuple((value // 3) * 4 % 9 for value in col) for col in orbit_raw]
    targets, moved_cusps = [], []
    for cusp in source.cusps:
        num, down = lift(cusp, 54)
        targets.append(target.cusp_index[target.key(*primitive(3 * num, down))])
        moved = source.cusp_index[source.key(*primitive(3 * num + down, 3 * down))]
        moved_cusps.append(moved)
        index = len(targets) - 1
        need(all((left - right) % den == 0 for left, right in
                 zip(act(deck, columns[index]), columns[moved])), 'deck on cusp periods')
    target_den, target_paths = periods(target, 19)
    need(target_den == 21, 'target period denominator')
    target_matrix = [[0] + row for row in target_paths]
    keys = [[target.cusps[idx] for idx in orbit] for orbit in target_orbits]
    need(sorted(moved_cusps) == list(range(len(columns))) and
         all(targets[idx] == targets[moved_cusps[idx]] for idx in range(len(columns))), 'deck does not cover Z')
    levels = {1: -3, 2: 0, 3: 3, 6: 6, 9: -2, 18: -1}
    forders = [levels[gcd(down, 18)] for _, down in target.cusps]
    at = source.cusp_index[1, 9]
    away = moved_cusps[at]
    need(source.cusps[away] == (4, 9) and moved_cusps[0] == 0, 'control deck orientation')
    need(any(28 * (left - right) % den for left, right in zip(columns[at], columns[away])), 'zero control class')
    need(any(at in orbit and orbit == (at,) for orbit in source_orbits), 'control not K-rational')
    control = []
    for idx, dest in enumerate(targets):
        index = 3 if moved_cusps[idx] == idx else 1
        need(index * forders[dest] % 3 == 0, 'nonintegral div h')
        control.append(index * forders[dest] // 3 + 28 * (int(idx == at) - int(idx == away)))
    control_push = [sum(value for value, dest in zip(control, targets) if dest == idx)
                    for idx in range(len(target.cusps))]
    need(control_push == forders and sum(control) == 0, 'boundary control push is not div f')
    print('positive control: nonzero (1-g)E + div(h) pushes to div(f) at all', len(target.cusps), 'cusps')
    print('source/target cusp period denominators:', den, target_den, '; stable exponent', den // 3)
    print('Z geometric cusp orbits:', keys)
    if control_check is not None:
        control_check([control_push[orbit[0]] for orbit in target_orbits])
    rows = []
    for slot, vector in enumerate(VECTORS, 1):
        once = act(deck, vector)
        need(act(deck, act(deck, once)) == vector, 'deck not cubic')
        cocycle = [(left - right) % 9 for left, right in zip(once, vector)]
        coefficients = solve_nine(orbit_columns, cocycle)
        divisor = [0] * len(columns)
        for coeff, orbit in zip(coefficients, source_orbits[1:]):
            for idx in orbit:
                divisor[idx] = 28 * coeff
        divisor[0] = -sum(divisor)
        need(all((value - 21 * entry) % den == 0 for value, entry in zip(act(zip(*columns), divisor), cocycle)),
             'wrong exact source class')
        if slot == 1:
            raw_divisor = [value // 28 for value in divisor]
            need(any((value - 21 * entry) % den for value, entry in
                     zip(act(zip(*columns), raw_divisor), cocycle)), 'unprojected control not distinguished')
        pushed = [sum(value for value, dest in zip(divisor, targets) if dest == idx)
                  for idx in range(len(target.cusps))]
        need(sum(pushed) == 0 and all(value % 21 == 0 for value in act(target_matrix, pushed)),
             'not a principal push')
        need(all(len({pushed[idx] for idx in orbit}) == 1 for orbit in target_orbits), 'nonrational push')
        print('basis', slot, 'D/28 (nonzero geometric source coefficients):',
              [(source.cusps[idx], value // 28) for idx, value in enumerate(divisor) if value])
        print('basis', slot, 'push/28:', [pushed[orbit[0]] // 28 for orbit in target_orbits])
        rows.append([pushed[orbit[0]] for orbit in target_orbits])
    return keys, rows, [control_push[orbit[0]] for orbit in target_orbits]


if __name__ == '__main__':
    obtain()
