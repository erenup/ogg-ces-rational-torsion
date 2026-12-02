"""Primary periods and rational-point Hecke bounds on intermediate Jacobians."""

import argparse
from math import prod
from pathlib import Path
from runpy import run_path



def exact_periods(compact, paths, prime, power, guard=0):
    modulus = prime**power
    depth = 2 * power + guard + 1
    precision = prime**depth
    vals, rhs, change = FAREY['diagonal'](compact, prime, depth, payload=paths, track=True)
    need(len(vals) == len(compact) and max(vals) <= power, 'period precision too small')
    coordinates = [[prime**(power - val) * value % precision for value in row] for row, val in zip(rhs, vals)]
    solution = compose(transpose(change), coordinates, precision)
    need(compose(compact, solution, precision) == [[modulus * value % precision for value in row] for row in paths],
         'Hecke period identity at guard precision')
    return [[value % (modulus * prime**guard) for value in row] for row in solution]


def periods(curve, primary, power, geometric, slot=0, guard=0):
    orbits, galois = curve.orbits(1)
    for probe in DATA['probes'](curve.level, 4000):
        if geometric and curve.permutation(probe) != list(range(len(curve.cusps))):
            continue
        matrices = [(*matrix, 1) for matrix in FAREY['heilbronn'](probe)] + [
            (probe, 0, 0, probe, -1), (1, 0, 0, 1, -probe)]
        (compact, zero), (paths, boundary) = curve.operator(matrices)
        need(not any(map(any, zero)), 'noncompact Hecke action')
        raw = [[0] + row for row in transpose(paths)]
        ends = [[0] + row for row in transpose(boundary)]
        if not geometric:
            raw, ends = (OPERATORS['orbit_matrix'](matrix, orbits) for matrix in (raw, ends))
        need(not any(map(any, ends)), 'Hecke annihilator does not kill the input cusp divisors')
        if slot:
            slot -= 1
            continue
        return exact_periods(transpose(compact), raw, primary, power, guard), probe, orbits, galois
    raise ValueError('no period probe')


def log_order(rows, prime, power):
    return FAREY['log_image'](rows, prime, power) if rows and rows[0] else 0


def hecke(curve, primary, power, bound, raw, orbits, galois, mutation=''):
    modulus = primary**power
    lower = OPERATORS['orbit_matrix'](raw, orbits)
    stable = log_order(lower, primary, power)
    probes = DATA['probes'](curve.level, bound)
    star = CERT['operator'](curve, [(-1, 0, 0, 1, 1), (1, 0, 0, 1, -1)])
    stack = star[:]
    for probe in probes:
        stack.extend(OPERATORS['upper_operator'](curve, probe, mutation))
    need(not any(map(any, compose(stack, lower, modulus))), 'stable periods not killed')
    upper, factors = null(stack, primary, power, True)
    count = prod(factors)
    geo = log_order(raw, primary, power)
    differences = [[row[dest] - row[idx] for idx, dest in enumerate(perm)] for perm in galois for row in raw]
    fixed = geo - log_order(differences, primary, power)
    inside = geo - log_order(compose(stack, raw, modulus), primary, power)
    sizes, reps = RED['quotient_basis'](upper, lower, primary, power)
    need(count == prod(sizes) * primary**stable and count % primary**inside == 0 and stable <= fixed <= inside,
         'inconsistent embedded primary groups')
    return stable, factors, geo, fixed, inside, sizes, reps, upper, lower, stack


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--level', type=int, choices=DATA['CASES'])
    parser.add_argument('--stable', action='store_true')
    parser.add_argument('--bound', type=int, default=43)
    parser.add_argument('--power', type=int, default=14)
    parser.add_argument('--period-slot', type=int, default=0)
    parser.add_argument('--mutate', choices=('diamond',), default='')
    opts = parser.parse_args()
    need(not opts.mutate or (not opts.stable and (opts.level is None or opts.level in DATA['TARGETS'])
                            and all(DATA['probes'](level, opts.bound) for level in ([opts.level] if opts.level else DATA['TARGETS']))),
         'diamond control needs a nonempty target Hecke stack')
    for level, cases in DATA['CASES'].items():
        if opts.level and level != opts.level or not opts.stable and level not in DATA['TARGETS']:
            continue
        primary = 3 if level == 133 else 2
        labels = [*cases, DATA['CONTROLS'][level]] if opts.stable else [DATA['TARGETS'][level]]
        for gen in labels:
            curve = DATA['curve_for'](level, gen)
            raw, probe, orbits, galois = periods(curve, primary, opts.power, not opts.stable, opts.period_slot)
            common = f'{level}\t{",".join(map(str, gen))}\t{primary}\t{curve.genus}\t{probe}'
            if opts.stable:
                print(common, log_order(raw, primary, opts.power), sep='\t', flush=True)
            else:
                stable, factors, geo, fixed, inside, sizes, _, _, _, stack = hecke(curve, primary, opts.power,
                                                                                  opts.bound, raw, orbits, galois, opts.mutate)
                _, bare = null(stack[len(curve.absolute):], primary, opts.power, True)
                print(common, f'C={primary}^{stable}', f'U={factors}', f'G={primary}^{geo}', f'Gfix={primary}^{fixed}',
                      f'GcapU={primary}^{inside}', f'U/C={sizes}', f'U/(GcapU)={prod(factors)//primary**inside}',
                      f'Hecke_without_star={bare}', f'nonreal_cosets_mod_C={(prod(bare)-prod(factors))//primary**stable}',
                      sep='\t', flush=True)


try:
    DATA = run_path(str(Path(__file__).with_name('curves.py')))
    RED, OPERATORS, FAREY, CERT, need, transpose = (DATA[key] for key in ('RED', 'OPERATORS', 'FAREY', 'CERT', 'need', 'transpose'))
    compose, null = RED['compose'], RED['null']
    if __name__ == '__main__':
        main()
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
