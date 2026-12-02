"""Certify a zero control at 85 and a two-sheeted rationality obstruction at 160."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent


def factors(matrix, power):
    return [2**(power - value) for value in reversed(FAREY['diagonal'](matrix, 2, power)[0])]


def annihilator(columns, power):
    return null(transpose(columns), 2, power)[0]


def compact_map(source, target, images):
    source.verify_relations(images)
    relative = [images[idx] for idx in source.chords]
    paths = [0] * len(source.cusps)
    for child, parent, edge, sign in source.tree[1:]:
        paths[child] = paths[parent] + sign * relative[edge]
    cycles = [relative[edge] + paths[source.endpoints[source.chords[edge]][0]]
              - paths[source.endpoints[source.chords[edge]][1]] for edge in source.absolute]
    compact, boundary = target.split(cycles)
    need(not any(map(any, boundary)), 'compact image has boundary')
    return transpose(compact)


def both_maps(base, cover, mutation):
    level = base.level
    sheets = set(cover.subgroup) | {7 * unit % level for unit in cover.subgroup}
    need(level == cover.level and set(base.subgroup) == sheets and len(base.subgroup) == 2 * len(cover.subgroup),
         'the indicated sheets do not partition the subgroup')
    pull = compact_map(base, cover, [sum(cover.raw[(sheet * first % level) * level + sheet * second % level]
                                         for sheet in (1, 7)) for first, second in base.pairs])
    push = compact_map(cover, base, [base.raw[first * level + second] for first, second in cover.pairs])
    if mutation == 'transfer':
        pull = [[2 * value for value in row] for row in pull]
    pull_columns = transpose(pull)
    need(all(sum(left * right for left, right in zip(row, column)) == 2 * int(idx == pos)
             for idx, row in enumerate(push) for pos, column in enumerate(pull_columns)),
         'push-pull is not degree two')
    return pull


def on_cover(base, cover, raw, known, socle, upper, power, slot, mutation):
    modulus = 2**power
    geometric, probe, orbits, galois = MATH['periods'](cover, 2, power, True, slot=slot)
    stable = DATA['OPERATORS']['orbit_matrix'](geometric, orbits)
    order_geo, order_stable = (prod(factors(matrix, power)) for matrix in (geometric, stable))
    changes = [[row[dest] - row[idx] for idx, dest in enumerate(perm)] for perm in galois for row in geometric]
    need(order_geo == order_stable * prod(factors(changes, power)), 'fixed cusps upstairs are not stable periods')
    pull = both_maps(base, cover, mutation)
    landing = [base.cusp_index[base.key(*cusp)] for cusp in cover.cusps]
    need(Counter(landing) == {idx: 2 for idx in range(len(base.cusps))}, 'geometric cusp fibres are not double')
    divisor_map = [[int(dest == idx) - int(dest == 0) for idx in range(len(base.cusps))] for dest in landing]
    need(compose(pull, raw, modulus) == compose(geometric, divisor_map, modulus), 'transfer of cusp differences')
    ann_geo, ann_fixed = (annihilator(matrix, power) for matrix in (geometric, stable))
    need(not any(map(any, compose(ann_fixed, compose(pull, known, modulus), modulus))), 'rational lower group did not pull to stable cusps')
    images = compose(pull, transpose(socle), modulus)
    if mutation == 'skip-cover':
        geo_test = compose(annihilator(raw, power), transpose(socle), modulus)
    else:
        geo_test = compose(ann_geo, images, modulus)
    need(not any(map(any, geo_test)), 'last multiples escape the geometric cusp group')
    fixed_test = compose(ann_fixed, images, modulus)
    need(factors(fixed_test, power) == [2] * len(socle), 'an order-two class escaped separation')
    upper_images = compose(pull, transpose(upper), modulus)
    image_indices = [prod(factors(compose(ann, upper_images, modulus), power)) for ann in (ann_geo, ann_fixed)]
    print(f'  double cover H=(-1,49,31) genus={cover.genus} cusps={len(cover.cusps)} '
          f'log2(G,G_fixed)=({order_geo.bit_length()-1},{order_stable.bit_length()-1}) '
          f'images_of_U_mod_(G,G_fixed)={image_indices} binary_rank={len(socle)}')
    return probe, image_indices


def analyze(level, power, slot, options):
    gens = {85: (2, 9), 160: (7, 31)}[level]
    curve = DATA['curve_for'](level, gens)
    modulus = 2**power
    wide, probe, orbits, galois = MATH['periods'](curve, 2, power, True, slot=slot, guard=2 if level == 160 else 0)
    raw = [[value % modulus for value in row] for row in wide]
    stable_log, real, geo_log, fixed_log, inside_log, sizes, _, upper, stable, stack = MATH['hecke'](
        curve, 2, power, 43, raw, orbits, galois)
    _, bare = null(stack[len(curve.absolute):], 2, power, True)
    cusp_factors = factors(stable, power)
    need(fixed_log == stable_log and prod(cusp_factors) == 2**stable_log, 'stable subgroup mismatch')
    print(f'N={level} H={gens} genus={curve.genus} cusps={len(curve.cusps)} C={cusp_factors} '
          f'log2(C,G,Gfixed,GcapU)=({stable_log},{geo_log},{fixed_log},{inside_log})')
    print(f'  bare={bare} order={prod(bare)}; real={real} order={prod(real)}; U/C={sizes}; '
          f'nonreal_cosets_mod_C={(prod(bare)-prod(real))//2**stable_log}')
    if level == 85:
        matrix = DATA['OPERATORS']['upper_operator'](curve, 3)
        count = DATA['OPERATORS']['reduction_order'](curve, 3, matrix, 'count' if options.mutate == 'count' else '')
        need((count & -count) == 2**stable_log, 'reduction upper bound does not meet the stable subgroup')
        print(f'  F3_order={count} compact_abs_det={count**2} rational_cosets_mod_C=1 '
              f'real_cosets_excluded={prod(sizes)-1} J(Q)[2^inf]={cusp_factors} order={2**stable_log}')
        if options.probes:
            print(f'  period prime={probe}')
        return
    bits = (0, 0, 0) if options.mutate == 'sign' else (0, 0, 1)
    signs = ROOT['sign_table'](curve, (-1, *gens), bits)
    need(signs is not None, 'not a rational sign character')
    witness = ROOT['arithmetic_root'](curve, 2, power, wide, orbits, 0, signs)
    need(not any(ROOT['evaluate'](stack, witness, modulus)), 'sign point fails Hecke/star')
    need(any(ROOT['evaluate'](annihilator(raw, power), witness, modulus)), 'sign point is geometrically cuspidal')
    known = transpose(transpose(stable) + [witness])
    lower_factors = factors(known, power)
    need(prod(lower_factors) == 2**(stable_log+1), 'sign does not give exactly two cosets')
    orders, reps = RED['quotient_basis'](upper, known, 2, power)
    need(prod(orders) * prod(lower_factors) == prod(real), 'rational quotient basis incomplete')
    socle = [[(size // 2) * value % modulus for value in rep] for size, rep in zip(orders, reps)]
    cover = DATA['curve_for'](level, (49, 31))
    cover_prime, image_indices = on_cover(curve, cover, raw, known, socle, upper, power, slot, options.mutate)
    need(image_indices[1] == prod(orders), 'pullback modulo fixed cusps loses upper cosets')
    print(f'  weight=0 sign_bits={bits} witness_order={modulus//gcd(modulus,*witness)} '
          f'U/K={orders} nonzero_order_two_classes_excluded={2**len(orders)-1}')
    if options.vectors:
        for idx, (order, vector) in enumerate(zip([2, *orders], [witness, *reps])):
            common = gcd(modulus, *vector)
            print('vector', 'W_mod_C' if idx == 0 else f'generator_{idx}_mod_K', order, modulus // common,
                  ','.join(str(entry // common) for entry in vector), sep='\t')
    counts = Counter()
    for coords in product(*(range(size) for size in orders)):
        order = max(size // gcd(size, coeff) for size, coeff in zip(orders, coords))
        if order != 1:
            counts[order//2] += 2
        if options.cosets:
            print('  U/K', ','.join(map(str, coords)), 'two stable cosets', 'rational' if order == 1
                  else f'nonrational: transfer after multiplying by {order//2}', sep='\t')
    need(sum(counts.values()) + 2 == prod(sizes), 'incomplete stable-coset decisions')
    print(f'  rational_cosets_mod_C=2 rejected_real_cosets_by_multiple={sorted(counts.items())} '
          f'J(Q)[2^inf]={lower_factors} order={prod(lower_factors)}')
    if options.probes:
        print(f'  period primes base={probe} cover={cover_prime}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--level', type=int, choices=(85, 160))
    parser.add_argument('--power', type=int, choices=(14, 16), default=14)
    parser.add_argument('--period-slot', type=int, choices=(0, 1), default=0)
    parser.add_argument('--mutate', choices=('count', 'sign', 'transfer', 'skip-cover'), default='')
    parser.add_argument('--cosets', action='store_true')
    parser.add_argument('--vectors', action='store_true')
    parser.add_argument('--probes', action='store_true')
    args = parser.parse_args()
    need(not args.mutate or args.level == (85 if args.mutate == 'count' else 160), 'specify level for mutation')
    for selected in ((args.level,) if args.level else (85, 160)):
        analyze(selected, args.power, args.period_slot, args)


try:
    for source, digest in {
        HERE / 'curves.py': '9ce295a7ec995ec9b680dba18af953a0ed014723ecf6c48e79142a762628ffa0',
        HERE / 'periods.py': '651a5338d32a0fc695a09c4fd7152178e2b7b8b03057940a57ad85797d0e269b',
        HERE / 'roots.py': 'aaf217572f9089e01f18f4067531049e3bbd8ff4b880894df3a00a246977c225',
        HERE / 'lib' / 'cusp_periods.py': 'd072fc4e5911fffe100c0413d9360e68852d9699f6b2eedd74914f601dce3cc5',
        HERE / 'lib' / 'cusp_lattice.py': '8bbea6c8438ffbf88210e0d1e8bda55ea0e19e8cd2b107c6780ffe7a93faa9c6',
    }.items():
        if sha256(source.read_bytes()).hexdigest() != digest:
            raise ValueError('changed modular-symbol input: ' + source.name)
    ROOT = run_path(str(HERE / 'roots.py'))
    MATH, DATA, RED, FAREY, need, transpose, compose, null = (ROOT[key] for key in
        ('CALC', 'DATA', 'RED', 'FAREY', 'need', 'transpose', 'compose', 'null'))
    if __name__ == '__main__':
        main()
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
