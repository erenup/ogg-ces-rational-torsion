"""Bound the 3-primary plane from integral compact cycles, not a counting assumption."""

from itertools import product
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
ROW = run_path(str(HERE / 'coordinates.py'))
GENERIC, need = ROW['GENERIC'], ROW['need']
FAREY = GENERIC['FAREY']


def identity(size):
    return [[int(row == column) for column in range(size)] for row in range(size)]


def mul(left, right):
    columns = list(zip(*right))
    return [[sum(value * entry for value, entry in zip(row, column)) for column in columns] for row in left]


def diagonal(rows, width, modulus):
    work = [[value % modulus for value in row] for row in rows]
    change = identity(width)
    divisors = [modulus] * width
    for pos in range(min(len(work), width)):
        divisor, ridx, cidx = min((gcd(val, modulus), idx, col) for idx in range(pos, len(work))
                                  for col, val in enumerate(work[idx][pos:], pos))
        if divisor == modulus:
            break
        divisors[pos] = divisor
        work[pos], work[ridx] = work[ridx], work[pos]
        for row in work + change:
            row[pos], row[cidx] = row[cidx], row[pos]
        unit = pow(work[pos][pos] // divisor, -1, modulus)
        base = work[pos] = [val * unit % modulus for val in work[pos]]
        for idx in range(pos + 1, len(work)):
            row = work[idx]
            coeff = row[pos] // divisor
            if coeff:
                work[idx] = [(val - coeff * other) % modulus for val, other in zip(row, base)]
        coefficients = [(col, base[col] // divisor) for col in range(pos + 1, width) if base[col]]
        for row in work + change:
            for col, coeff in coefficients:
                row[col] = (row[col] - coeff * row[pos]) % modulus
    need(all(all(val == (divisors[idx] % modulus if idx == col else 0) for col, val in enumerate(row))
             for idx, row in enumerate(work)), 'failed modular diagonalization')
    return divisors, change


def subgroup(generators, width, modulus):
    divisors, change = diagonal(generators, width, modulus)
    annihilator = [[val * (modulus // divisor) % modulus for val in col]
                   for divisor, col in zip(divisors, zip(*change)) if divisor > 1]
    need(all(not any(val % modulus for val in row) for row in mul(annihilator, list(zip(*generators)))),
         'annihilator loses a generator')
    orders = sorted(modulus // divisor for divisor in divisors if divisor < modulus)
    return orders, annihilator


def stable(surface, conductor, periods, modulus):
    den, rows = periods
    primary = 1
    while den % (3 * primary) == 0:
        primary *= 3
    need(modulus % primary == 0, 'primary period exceeds comparison precision')
    scalar = (modulus // primary) * pow(den // primary, -1, primary)
    columns = list(zip(*[[0] + row for row in rows]))
    orbits = surface.orbits(conductor)[0]
    generators = [tuple(scalar * sum(col) % modulus for col in zip(*(columns[idx] for idx in orbit)))
                  for orbit in orbits[1:]]
    return generators


def cycle_map(source, target, images):
    columns = []
    for pair in source.pairs:
        top, down = FAREY['BASE']['representative_with_bottom_row'](pair, source.level)
        left, right = [sum(ROW['integral'](target, *point) for point in images(num, den)) for num, den in zip(top, down)]
        columns.append(left - right)
    source.verify_relations(columns)
    edges = [columns[idx] for idx in source.chords]
    paths = [0] * len(source.cusps)
    for child, parent, edge, sign in source.tree[1:]:
        paths[child] = paths[parent] + sign * edges[edge]
    cycles = []
    for edge in source.absolute:
        start, end = source.endpoints[source.chords[edge]]
        cycles.append(edges[edge] + paths[start] - paths[end])
    compact, boundary = target.split(cycles)
    need(not any(map(any, boundary)), 'map is not compact')
    return list(map(list, zip(*compact)))


def eisenstein(surface, prime, galois):
    need(gcd(prime, 54) == 1 and FAREY['BASE']['is_prime'](prime), 'inadmissible prime')
    matrices = [(*entry, 1) for entry in FAREY['heilbronn'](prime)]
    operator = GENERIC['CERT']['operator']
    hecke = operator(surface, matrices)
    diamond_plus = operator(surface, [(prime, 0, 0, prime, 1), (1, 0, 0, 1, prime)])
    level = surface.level
    top = pow(prime, -1, level)
    last = pow(top, -1, level**2)
    side = (top * last - 1) // level

    def diamond(num, den):
        return top * num + side * den, level * num + last * den

    def branches(num, den):
        return [(num + idx * den, prime * den) for idx in range(prime)] + [diamond(prime * num, den)]

    direct = cycle_map(surface, surface, branches)
    direct_diamond = cycle_map(surface, surface, lambda num, den: [diamond(num, den)])
    need(direct == hecke and all(all(left == right + prime * int(idx == col) for col, (left, right) in
         enumerate(zip(row, other))) for idx, (row, other) in enumerate(zip(diamond_plus, direct_diamond))),
         'left double coset and right Heilbronn/diamond disagree')
    action = mul(diamond_plus, galois)
    return [[left - right for left, right in zip(row, other)] for row, other in zip(hecke, action)]


def agrees_on_periods(source, target, matrix, transform, source_periods, target_periods):
    den, rows = source_periods
    other_den, other_rows = target_periods
    actual = mul(matrix, [[0] + row for row in rows])
    expected = list(zip(*[[0] + row for row in other_rows]))
    for idx, cusp in enumerate(source.cusps):
        column = ROW['lift'](cusp, source.level)
        label = target.key(*ROW['primitive'](*transform(*column)))
        dest = target.cusp_index[label]
        need(all((row[idx] * other_den - val * den) % (den * other_den) == 0
                 for row, val in zip(actual, expected[dest])), 'map disagrees on a cusp period')


def main():
    source = GENERIC['Surface'](54, (1, 17, 19, 35, 37, 53))
    width = 2 * source.genus
    need((width, len(source.cusps)) == (20, 36), 'wrong curve')
    modulus = 243
    source_periods = GENERIC['CERT']['periods'](source, 109)
    need(source_periods == GENERIC['CERT']['periods'](source, 163) and source_periods[0] == 189,
         'period inversions fail')
    print('compact rank, geometric cusps, geometric denominator:', width, len(source.cusps), source_periods[0])
    stable_k = stable(source, 3, source_periods, modulus)
    cusp_orders, cusp_test = subgroup(stable_k, width, modulus)
    lower = prod(cusp_orders)
    rational = stable(source, 1, source_periods, modulus)
    rat_orders, rat_test = subgroup(rational, width, modulus)
    print('source stable K, source stable Q:', cusp_orders, rat_orders)
    reflection = lambda top, down: (-top, down)
    conjugation = cycle_map(source, source, lambda top, down: [reflection(top, down)])
    agrees_on_periods(source, source, conjugation, reflection, source_periods, source_periods)
    deck = ROW['translation'](source)
    agrees_on_periods(source, source, deck, lambda num, den: (3 * num + den, 3 * den), source_periods, source_periods)
    square = mul(deck, deck)
    need(mul(conjugation, conjugation) == identity(width) and
         mul(deck, square) == identity(width) and mul(conjugation, deck) == mul(square, conjugation),
         'wrong geometric map')
    trace = [[val + int(idx == col) for col, val in enumerate(row)] for idx, row in enumerate(conjugation)]
    stack = eisenstein(source, 5, conjugation)
    determinant = run_path(str(ROW['LIB'] / 'determinants.py'))['determinant_bareiss'](stack)
    divisors, _ = diagonal(stack, width, modulus)
    order = prod(divisors)
    print('inert E5, determinant:', determinant, 'kernel factors', [val for val in divisors if val > 1], 'order', order)
    need(max(divisors) < modulus and determinant % order == 0 and (determinant // order) % 3 != 0,
         'finite grid does not exhaust the 3-primary kernel')
    restrictions = mul(rat_test, trace)
    marked = mul(restrictions, deck)
    for name, rows in [('quadratic trace', restrictions), ('quadratic trace after deck', marked)]:
        stack.extend(rows)
        divisors, _ = diagonal(stack, width, modulus)
        print('after', name, [val for val in divisors if val > 1], 'order', prod(divisors))
    vectors = [[val * (modulus // 9) for val in vector] for vector in ROW['VECTORS']]
    both = stable_k + vectors
    upper_orders, _ = subgroup(both, width, modulus)
    print('generated candidate group', upper_orders, 'order', prod(upper_orders), 'index', prod(upper_orders) // lower)
    need(all(not any(val % modulus for val in row) for row in mul(stack, list(zip(*both)))), 'candidate not in kernel')
    residues = set()
    for left, right in product(range(3), repeat=2):
        point = [left * first + right * other for first, other in zip(*vectors)]
        residues.add(tuple(val % modulus for val in ROW['act'](cusp_test, point)))
    need(len(residues) == 9 and all(not any(3 * val % modulus for val in residue) for residue in residues),
         'not nine exponent-three cosets')
    print('distinct candidate cosets, all killed by three:', len(residues))
    alternate = eisenstein(source, 7, identity(width)) + eisenstein(source, 11, conjugation) + restrictions + marked
    alt_divisors, _ = diagonal(alternate, width, modulus)
    need(alt_divisors == divisors and all(not any(val % modulus for val in row) for row in mul(alternate, list(zip(*both)))),
         'alternate prime pair does not give the same plane')
    false_split = eisenstein(source, 5, identity(width))
    need(any(val % modulus for row in mul(false_split, list(zip(*stable_k))) for val in row), 'inert-as-split not rejected')
    print('alternate split 7 + inert 11 and both traces give the same plane; inert 5 treated as split loses a stable cusp')
    need(rat_orders == [3, 3, 9, 9] and lower == 3**10 and prod(divisors) == prod(upper_orders) == 9 * lower,
         'bounds did not meet')


if __name__ == '__main__':
    main()
