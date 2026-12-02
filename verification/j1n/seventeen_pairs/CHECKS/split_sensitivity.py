"""Omit the count at the torsion prime and recover the bounds by other operators."""

from itertools import count, islice
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
ROWS = run_path(str(HERE / 'rows.py'))
SYMBOLS, CERT, need = (ROWS[key] for key in ('SYMBOLS', 'CERT', 'need'))


def valuation(value, prime):
    need(value > 0, 'nonpositive order')
    power = 0
    while value % prime == 0:
        power += 1
        value //= prime
    return power


def conjugate(curve, prime, star):
    change = CERT['operator'](curve, [(prime, 0, 0, prime, 1), (1, 0, 0, 1, prime)])
    twist = CERT['matmul'](change, star)
    base = SYMBOLS['upper_operator'](curve, prime)
    return [[val + plus - minus for val, plus, minus in zip(row, add, sub, strict=True)]
            for row, add, sub in zip(base, change, twist, strict=True)]


def other_bounds(curve, mark, orbits, generators, matrices, counts):
    den, raw, stable, lower, geometric, fixed = ROWS['cusp_data'](curve, mark, orbits, generators)
    star = CERT['operator'](curve, [(-1, 0, 0, 1, 1)])
    order = prod(lower)
    need(order == fixed, 'stable/fixed intersection')
    if mark == 4:
        split = [prime for prime in matrices if prime != 5]
        inert = list(islice((prime for prime in count(3, 4) if curve.level % prime and SYMBOLS['prime'](prime)), 6))
        need(5 not in split + inert and all(curve.level % prime for prime in split + inert), 'inadmissible five-primary probe')
        stack = [row for prime in split for row in matrices[prime]]
        for prime in inert:
            stack.extend(conjugate(curve, prime, star))
        ROWS['kills'](stack, stable, den, 'stack without five loses a stable divisor')
        vals, _, _ = ROWS['FAREY']['diagonal'](stack, 5, 2)
        need(len(vals) == 2 * curve.genus and max(vals) < 2, 'five-primary Smith computation is truncated')
        factors = [5 ** val for val in vals if val]
        cusps = [5 ** valuation(val, 5) for val in lower if val % 5 == 0]
        need(factors == cusps, 'remaining kernel differs from embedded stable five-part')
        print('(4,16) no count or operator at 5 in the 5-primary bound; split', split, 'conjugate', inert,
              'kernel factors', factors, 'order', prod(factors), '= |C5| (stable generators killed).')
    else:
        need(mark == 6 and curve.level == 72, 'unexpected secondary computation')
        stack = [row for mat in matrices.values() for row in mat] + conjugate(curve, 5, star)
        point_bound = gcd(*counts.values())
        factors = SYMBOLS['smith_mod'](stack, point_bound ** 2)
        ROWS['check_local'](stack, [val for val in factors if val > 1], 2 * curve.genus)
        ROWS['kills'](stack, stable, den, 'conjugate stack loses cusps')
        inside = SYMBOLS['divisible'](geometric, prod(ROWS['image'](ROWS['action'](stack, raw, den), den)))
        multiple = SYMBOLS['divisible'](prod(factors), inside)
        quotient = SYMBOLS['divisible'](point_bound, order)
        need((quotient, multiple) == (16, 9) and gcd(point_bound, multiple * fixed) == order, 'bounds do not meet at (6,12)')
        print('(6,12) |C| =', order, '; split count gcd =', point_bound, '=', quotient, '* |C|;',
              '|U| =', prod(factors), '|U intersect A| =', inside, '; cusp-corrected kernel bound =',
              fixed * multiple, '=', multiple, '* |C|; gcd =', gcd(point_bound, multiple * fixed))


def check(pairs):
    need(len(pairs) == 17 and set(pairs) == set(ROWS['CASES']), 'incomplete table')
    changes = []
    print('For each split prime r: r: v_r(gcd of all counts)/v_r(gcd omitting the count at r).')
    for mark, second in sorted(pairs):
        curve, orbits, generators = ROWS['field_and_surface'](mark, second)
        if not curve.genus:
            print(f'({mark},{second}) genus zero; no split count used.')
            continue
        primes = ROWS['primes'](mark, curve.level, 6)
        matrices, counts = {}, {}
        for prime in primes:
            ROWS['admissible'](mark, curve.level, prime)
            matrices[prime] = SYMBOLS['upper_operator'](curve, prime)
            counts[prime] = SYMBOLS['reduction_order'](curve, prime, matrices[prime])
        all_counts = gcd(*counts.values())
        entries = []
        for prime in primes:
            without = gcd(*(value for key, value in counts.items() if key != prime))
            before, after = valuation(all_counts, prime), valuation(without, prime)
            entries.append(f'{prime}:{before}/{after}')
            if before != after:
                changes.append((mark, second, prime, before, after))
        print(f'({mark},{second})', *entries, flush=True)
        if (mark, second) in ((4, 16), (6, 12)):
            other_bounds(curve, mark, orbits, generators, matrices, counts)
    need(changes == [(4, 16, 5, 4, 6)], 'unexpected split-count sensitivity')
    print('Changed (M,N,r,with,without):', changes)
