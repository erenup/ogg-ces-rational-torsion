"""Test rational sign and Hodge torsors in compact homology coordinates."""

import argparse
from collections import deque
from itertools import product
from math import gcd, prod
from pathlib import Path
from runpy import run_path



def sign_table(curve, gens, bits):
    group = {1: 0}
    for unit, bit in zip(gens, bits):
        new = {}
        for first, val in group.items():
            current, parity = first, val
            while current not in new:
                new[current] = parity
                current, parity = current * unit % curve.level, parity ^ bit
            if new[current] != parity or new[first] != val:
                return None
        group = new
    need(set(group) == set(curve.subgroup), 'sign domain')
    need(all(group[left * right % curve.level] == (group[left] ^ group[right])
             for left in group for right in group), 'not a character')
    return group


def dual_edges(curve, weight, signs):
    level = curve.level
    pos = {(unit * low % level, unit * bot % level): idx for idx, (low, bot) in enumerate(curve.pairs)
           for unit in curve.subgroup}
    start = pos[0, 1]
    lifts = {start: (0, 1, 0)}
    queue = deque([start])
    steps = [(curve.reverse, -3, 0), (curve.rotate, -4, -1)]
    while queue:
        idx = queue.popleft()
        low, bot, exp = lifts[idx]
        for perm, phase, extra in steps:
            pair = bot, (extra * bot - low) % level
            dest = perm[idx]
            need(pos[pair] == dest, 'wrong Schreier step')
            if dest not in lifts:
                lifts[dest] = (*pair, (exp + phase) % 12)
                queue.append(dest)
    need(len(lifts) == len(curve.pairs), 'incomplete transversal')
    cochains = []
    for perm, phase, extra in steps:
        row = []
        for idx in range(len(curve.pairs)):
            low, bot, exp = lifts[idx]
            left, right, newexp = lifts[perm[idx]]
            matches = [unit for unit in curve.subgroup if unit * left % level == bot
                       and (unit * right - extra * bot + low) % level == 0]
            need(len(matches) == 1, 'Schreier diamond')
            row.append((weight * (exp + phase - newexp) + 6 * signs[matches[0]]) % 12)
        cochains.append(row)
    across, around = cochains
    need(all((value + across[curve.reverse[idx]]) % 12 == 0 for idx, value in enumerate(across)), 'S squared')
    offsets = [0] * len(across)
    for tri in curve.triangles:
        need(len(tri) == 3 and sum(around[idx] for idx in tri) % 12 == 0, 'elliptic triangle or bad rotation')
        for parent, child in zip(tri, tri[1:]):
            offsets[child] = (offsets[parent] + around[parent]) % 12
    need(all(idx != other for idx, other in enumerate(curve.reverse)), 'open elliptic point')
    return [(value + offsets[idx] - offsets[curve.reverse[idx]]) % 12 for idx, value in enumerate(across)]


def arithmetic_root(curve, prime, power, raw, orbits, weight, signs, mutation=''):
    modulus, branching = prime**power, 12
    edges = dual_edges(curve, weight, signs)
    packed = sum(value * curve.raw[left * curve.level + right] for idx, ((left, right), value) in
                 enumerate(zip(curve.pairs, edges)) if idx < curve.reverse[idx])
    absolute, bounds = curve.split([packed])
    bound = [(-sum(bounds[0])) % branching] + [value % branching for value in bounds[0]]
    need(all(len({bound[idx] for idx in orbit}) == 1 for orbit in orbits), 'residues not Galois invariant')
    bound[0] = -sum(bound[1:])
    if mutation == 'boundary':
        moved = next(orbit for orbit in orbits if len(orbit) > 1)
        bound[moved[0]] += branching
        bound[0] -= branching
    need(all(len({bound[idx] for idx in orbit}) == 1 for orbit in orbits), 'unstable integral residue lift')
    part = 1
    while branching % (part * prime) == 0:
        part *= prime
    scalar = pow(branching // part, -1, modulus)
    result = []
    for coord, row in zip(absolute[0], raw):
        value = modulus * coord + sum(period * coefficient for period, coefficient in zip(row, bound))
        need(value % part == 0, 'root exceeds chosen precision')
        result.append(value // part * scalar % modulus)
    need(tuple(branching * coord % modulus for coord in result) == evaluate(raw, bound, modulus), 'root divisor identity')
    return result


def evaluate(rows, vector, mod):
    return tuple(sum(left * right for left, right in zip(row, vector)) % mod for row in rows)


def analyze(level, power, bound, mutation='', mode='summary', period_slot=0):
    gens = DATA['TARGETS'][level]
    curve = DATA['curve_for'](level, gens)
    prime = 3 if level == 133 else 2
    modulus = prime**power
    wide, probe, orbits, galois = CALC['periods'](curve, prime, power, True, slot=period_slot, guard=2)
    raw = [[value % modulus for value in row] for row in wide]
    stable, factors, geo, fixed, inside, sizes, reps, upper, lower, stack = CALC['hecke'](
        curve, prime, power, bound, raw, orbits, galois)
    need(fixed == stable, 'fixed geometric subgroup exceeds stable periods')
    ann_stable = null(transpose(lower), prime, power)[0]
    ann_geo = null(transpose(raw), prime, power)[0]
    named = {}
    for coord in product(*(range(size) for size in sizes)):
        point = [sum(coefficient * entry for coefficient, entry in zip(coord, column)) % modulus for column in zip(*reps)]
        syndrome = evaluate(ann_stable, point, modulus)
        need(syndrome not in named, 'duplicate upper coset')
        named[syndrome] = (coord, point)
    rational = {tuple(0 for _ in ann_stable)}
    root_vectors = []
    if mode == 'vectors':
        for idx, (size, rep) in enumerate(zip(sizes, reps), 1):
            divisor = gcd(modulus, *rep)
            print(level, prime, idx, size, modulus // divisor, ','.join(str(value // divisor) for value in rep), sep='\t')
    for weight in (0, 1, 2):
        for tail in product((0, 1), repeat=len(gens)):
            bits = (weight % 2, *tail)
            signs = sign_table(curve, (-1, *gens), bits)
            if signs is None:
                continue
            point = arithmetic_root(curve, prime, power, wide, orbits, weight, signs, mutation)
            need(not any(evaluate(stack, point, modulus)), 'rational Kummer root fails Hecke/star')
            key = evaluate(ann_stable, point, modulus)
            if key in rational or mutation == 'drop-roots':
                continue
            need(key in named and any(evaluate(ann_geo, point, modulus)), 'new rational root not outside geometric cusps')
            root_vectors.append(point)
            old = list(rational)
            order = modulus // gcd(modulus, *key)
            for idx in range(order):
                rational.update(tuple((left + idx * right) % modulus for left, right in zip(entry, key)) for entry in old)
            if mode == 'summary':
                print(f'  witness weight={weight} signs={bits} coset={named[key][0]} relative_order={order}', flush=True)
    need(rational <= named.keys(), 'arithmetic generators escape upper quotient')
    geo_plus = {evaluate(ann_geo, named[key][1], modulus) for key in rational}
    rejected = {}
    counts = {}
    for key, (coord, point) in named.items():
        if key in rational:
            if mode == 'cosets':
                print(level, prime, ','.join(map(str, coord)), 'rational', '-', '-', sep='\t')
            continue
        multiple = 1
        while tuple(multiple * entry % modulus for entry in key) not in rational:
            sign = evaluate(ann_geo, [multiple * entry for entry in point], modulus)
            if sign in geo_plus:
                witnesses = [entry for entry in rational if evaluate(ann_geo, named[entry][1], modulus) == sign]
                need(len(witnesses) == 1, 'geometric translate not unique modulo stable')
                witness = witnesses[0]
                need(any((multiple * value - other) % modulus for value, other in zip(key, witness)), 'fixed obstruction lost')
                rejected[coord] = multiple, named[witness][0]
                counts[multiple] = counts.get(multiple, 0) + 1
                if mode == 'cosets':
                    print(level, prime, ','.join(map(str, coord)), 'not-rational', multiple,
                          ','.join(map(str, named[witness][0])), sep='\t')
                break
            multiple *= prime
        else:
            raise ValueError('upper coset remains undecided: ' + str(coord))
    need(len(rejected) + len(rational) == prod(sizes), 'did not decide every coset')
    vals = FAREY['diagonal'](transpose(transpose(lower) + root_vectors), prime, power)[0]
    invariants = [prime**(power - value) for value in reversed(vals)]
    need(prod(invariants) == len(rational) * prime**stable, 'order of embedded rational subgroup')
    if mode == 'summary':
        print(f'N={level} ell={prime} C={prime**stable} U={prod(factors)} U/C={sizes} '+
              f'rational_cosets={sorted(named[key][0] for key in rational)} rejected_by_multiple={sorted(counts.items())} '+
              f'J(Q)_primary={prod(invariants)} factors={invariants}', flush=True)
    return len(rational) * prime**stable


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--level', type=int, choices=DATA['TARGETS'])
    parser.add_argument('--power', type=int, default=14)
    parser.add_argument('--bound', type=int, default=43)
    parser.add_argument('--mutate', choices=('boundary', 'drop-roots'), default='')
    parser.add_argument('--period-slot', type=int, choices=(0, 1), default=0)
    parser.add_argument('--mode', choices=('summary', 'cosets', 'vectors'), default='summary')
    args = parser.parse_args()
    if args.mode == 'cosets':
        print('N\tell\tU_over_C_coordinates\tdecision\tdetecting_multiple\tsubtract_rational_coset')
    if args.mode == 'vectors':
        print('N\tell\tindex\torder_mod_C\tdenominator\tcompact_coordinates')
    for tested in ([args.level] if args.level else DATA['TARGETS']):
        analyze(tested, args.power, args.bound, args.mutate, args.mode, args.period_slot)


try:
    CALC = run_path(str(Path(__file__).with_name('periods.py')))
    DATA, FAREY, RED, need, transpose, compose, null = (CALC[key] for key in
        ('DATA', 'FAREY', 'RED', 'need', 'transpose', 'compose', 'null'))
    if __name__ == '__main__':
        main()
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
