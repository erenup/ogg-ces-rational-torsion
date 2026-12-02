"""The integral interface from compact coordinates to source cusp divisors and their pushes."""

from json import loads
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent


def need(test, reason):
    if not test:
        raise ValueError(reason)


def rebuild():
    coords = run_path(str(HERE / 'coordinates.py'))
    source = coords['GENERIC']['Surface'](54, (1, 17, 19, 35, 37, 53))
    target = coords['GENERIC']['Surface'](18, (1, 17))
    periods = coords['GENERIC']['CERT']['periods']
    den, paths = periods(source, 109)
    need(den == 189 and (den, paths) == periods(source, 163), 'coordinate interface period certificate')
    groups = source.orbits(3)[0]
    cols = list(zip(*[[0] + row for row in paths]))
    orbit_sums = [[sum(row) for row in zip(*(cols[idx] for idx in orbit))] for orbit in groups[1:]]
    need(all(value % 3 == 0 for col in orbit_sums for value in col), 'nonintegral projected orbit')
    dest = []
    for cusp in source.cusps:
        numer, denom = coords['lift'](cusp, 54)
        dest.append(target.cusp_index[target.key(*coords['primitive'](3 * numer, denom))])
    return dict(deck=[[entry % 9 for entry in row] for row in coords['translation'](source)],
                columns=[[4 * (val // 3) % 9 for val in col] for col in orbit_sums], orbits=[list(orbit) for orbit in groups],
                fibres=dest, keys=[list(key) for key in target.cusps], target_orbits=[list(orbit) for orbit in target.orbits(3)[0]])


def read():
    return loads((HERE / 'local_inputs.json').read_text())


def printed_vectors():
    rows = [line.split() for line in (HERE.parent / 'LEVEL_18.md').read_text().splitlines() if line.startswith(('V1:', 'V2:'))]
    need([row[0] for row in rows] == ['V1:', 'V2:'] and all(len(row) == 21 for row in rows), 'coordinate rows')
    return [list(map(int, row[1:])) for row in rows]


def decode(data, vectors):
    coords = run_path(str(HERE / 'coordinates.py'))
    product = run_path(str(HERE / 'tate.py'))
    groups, dest = data['orbits'], data['fibres']
    keys, target_groups = list(map(tuple, data['keys'])), data['target_orbits']
    target_keys = [[keys[idx] for idx in orbit] for orbit in target_groups]
    need(groups[0] == [0] and sorted(idx for group in groups for idx in group) == list(range(36)), 'source cusp partition')
    need(sorted(idx for group in target_groups for idx in group) == list(range(16)) and len(dest) == 36,
         'target cusp partition')
    source_degrees = {idx: len(group) for group in groups for idx in group}
    for group in target_groups:
        for idx in group:
            residue_degrees = [source_degrees[site] for site, image in enumerate(dest) if image == idx]
            sheets = 1 if gcd(keys[idx][1], 18) in (9, 18) else 3
            need(residue_degrees == [len(group)] * sheets, 'incorrect cusp ramification or residue splitting')
    core = data['columns']
    need(len(core) == len(groups) - 1 and all(len(col) == 20 for col in core) and len(data['deck']) == 20,
         'boundary matrix dimensions')
    algebraic, corrected = [], {}
    records = product['OLD']['read_representatives']()
    for vector, label, pair in zip(vectors, ('(1,0)', '(0,1)'), ((1, 0), (0, 1)), strict=True):
        need(len(vector) == 20 and all(0 <= value < 9 for value in vector), 'coordinates modulo nine')
        difference = [(right - left) % 9 for right, left in zip(coords['act'](data['deck'], vector), vector, strict=True)]
        fixed = product['lift_row'](records[label], groups)
        for side in ('product', 'algebraic'):
            if side == 'product':
                divisor = fixed
            else:
                coeffs = coords['solve_nine'](core, difference)
                divisor = product['expand']([-sum(len(group) * val for group, val in zip(groups[1:], coeffs, strict=True)), *coeffs], groups)
            actual = [sum(entry * divisor[group[0]] for entry, group in zip(row, groups[1:], strict=True)) % 9 for row in zip(*core)]
            need(actual == difference, 'printed coordinate does not give the projected divisor')
            pushes = [28 * sum(val for val, target in zip(divisor, dest, strict=True) if target == idx) for idx in range(16)]
            need(sum(pushes) == 0 and all(len({pushes[idx] for idx in group}) == 1 for group in target_groups), 'push not stable degree zero')
            if side == 'product':
                corrected[pair] = tuple(pushes[keys.index(key)] for key in product['CUSPS'])
            else:
                algebraic.append([pushes[group[0]] for group in target_groups])
    radicand = {1: -3, 2: 0, 3: 3, 6: 6, 9: -2, 18: -1}
    control = [radicand[gcd(group[0][1], 18)] for group in target_keys]
    return corrected, (target_keys, algebraic, control)


def verify():
    data = read()
    need(data == rebuild(), 'stored boundary differs from compact period and map computations')
    corrected, algebra = decode(data, printed_vectors())
    closed = run_path(str(HERE / 'closed_point.py'))
    need(algebra == closed['BASIS']['obtain'](), 'algebraic interface differs from full source push')
    direct = run_path(str(HERE / 'tate.py'))['repair']()
    need(all(direct[pair] == result for pair, result in corrected.items()), 'product interface differs from full source push')
    print('Both compact-to-divisor boundaries reproduce the separate full source calculations.')
