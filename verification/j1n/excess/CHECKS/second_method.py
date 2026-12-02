"""Second method at a squarefree level whose primes are all 1 mod 3: the periods on the curve of the largest group
with a given 3-Sylow subgroup.

Usage: python3 -I -B second_method.py LEVEL          (the rows of the level, by the period program principal.py beside this file)
       python3 -I -B second_method.py LEVEL list     (the eligible subgroups and their groups H only; no periods)
       python3 -I -B second_method.py controls       (planted inputs that must be refused)

For every eligible subgroup S of the 3-Sylow subgroup of (Z/LEVEL)^x (S in the logarithms to the least primitive roots)
it forms H = <-1> . S . (the elements of order prime to 3), checks that H has the expected order and contains no root of
u^2 + u + 1, loads principal.py once, and calls its function report on the row (LEVEL; generators of H). All rows of a
level are computed in one process. By the norm statement (STATEMENT.md section 2) the 3-primary part of F for every group
containing -1 with the 3-Sylow subgroup S is the 3-primary part of F for this H.
Eligible (STATEMENT.md section 5): every local projection of S is non-zero, and S has no element all of whose coordinates
have exact order 3.
Standard library only.
"""
import runpy
import sys
from math import gcd
from pathlib import Path


class Refusal(Exception):
    pass


def fail(message):
    raise Refusal(message)


def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            n //= d
            if n % d == 0:
                fail('level is not squarefree')
        else:
            d += 1
    if n > 1:
        out.append(n)
    return out


def primitive_root(p):
    factors = prime_factors_any(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in factors):
            return g
    fail('no primitive root')


def prime_factors_any(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def crt(residues, primes):
    level = 1
    for p in primes:
        level *= p
    total = 0
    for r, p in zip(residues, primes):
        m = level // p
        total += r * m * pow(m, -1, p)
    return total % level


def span(generators, moduli):
    zero = tuple(0 for _ in moduli)
    seen = {zero}
    frontier = [zero]
    while frontier:
        nxt = []
        for x in frontier:
            for g in generators:
                y = tuple((a + b) % t for a, b, t in zip(x, g, moduli))
                if y not in seen:
                    seen.add(y)
                    nxt.append(y)
        frontier = nxt
    return frozenset(seen)


def local_data(level):
    primes = prime_factors(level)
    if len(primes) < 2:
        fail('fewer than two primes')
    if any(p % 3 != 1 for p in primes):
        fail('a prime of the level is not 1 mod 3')
    lengths = []
    for p in primes:
        t = 1
        while (p - 1) % (3 * t) == 0:
            t *= 3
        lengths.append(t)
    roots = [primitive_root(p) for p in primes]
    cofactors = [(p - 1) // t for p, t in zip(primes, lengths)]
    three = [pow(g, m, p) for g, m, p in zip(roots, cofactors, primes)]
    prime_to_three = [pow(g, t, p) for g, t, p in zip(roots, lengths, primes)]
    return primes, lengths, three, prime_to_three


def all_subgroups(lengths):
    # every subgroup is reached from the trivial one by adjoining one element at a time
    elements = [()]
    for t in lengths:
        elements = [e + (k,) for e in elements for k in range(t)]
    trivial = span([], lengths)
    found = {trivial: []}
    frontier = [trivial]
    while frontier:
        nxt = []
        for group in frontier:
            base = found[group]
            for x in elements:
                if x in group:
                    continue
                bigger = span(base + [x], lengths)
                if bigger not in found:
                    found[bigger] = base + [x]
                    nxt.append(bigger)
        frontier = nxt
    return found


def is_eligible(group, lengths):
    rank = len(lengths)
    if any(all(x[i] == 0 for x in group) for i in range(rank)):
        return False
    if any(all(x[i] != 0 and (3 * x[i]) % lengths[i] == 0 for i in range(rank)) for x in group):
        return False
    return True


def row_for(level, primes, lengths, three, prime_to_three, group):
    rank = len(primes)
    gens, current = [], span([], lengths)
    for x in sorted(group, key=lambda v: sorted(v, reverse=True), reverse=True):
        if x not in current:
            gens.append(x)
            current = span(gens, lengths)
        if current == group:
            break
    units = [crt([pow(three[i], x[i], primes[i]) for i in range(rank)], primes) for x in gens]
    complement = [crt([prime_to_three[i] if j == i else 1 for j in range(rank)], primes) for i in range(rank)]
    complement = [c for c in complement if c != 1]
    row = units + complement
    members = {1}
    frontier = [1]
    allgens = [level - 1] + row
    while frontier:
        nxt = []
        for a in frontier:
            for g in allgens:
                b = a * g % level
                if b not in members:
                    members.add(b)
                    nxt.append(b)
        frontier = nxt
    if any(gcd(u, level) != 1 for u in members):
        fail('nonunit')
    if any((u * u + u + 1) % level == 0 for u in members):
        fail('the group contains a root of u^2+u+1')
    full = 1
    for p in primes:
        full *= p - 1
    sylow = 1
    for t in lengths:
        sylow *= t
    expected = len(group) * (full // sylow)
    if len(members) != expected:
        fail('order of H is %d, expected %d' % (len(members), expected))
    return gens, row, members, full // len(members)


def run(level, with_periods):
    primes, lengths, three, prime_to_three = local_data(level)
    subgroups = all_subgroups(lengths)
    eligible = [g for g in subgroups if is_eligible(g, lengths)]
    eligible.sort(key=lambda g: (-len(g), sorted(g)))
    print('# level', level, 'primes', primes, 'lengths of the 3-Sylows', lengths, 'subgroups', len(subgroups),
          'eligible', len(eligible), flush=True)
    module = None
    if with_periods:
        module = runpy.run_path(str(Path(__file__).resolve().parent / 'principal.py'))
        if 'report' not in module:
            fail('the period program has no function report')
        print('N\tgens_plus_sign\tgenus\tcusps\torbits\tHecke\tperiod_denominator\tp:A:image_delta:stable:F/stable\tverdict', flush=True)
    for group in eligible:
        gens, row, members, index = row_for(level, primes, lengths, three, prime_to_three, group)
        print('# S of order', len(group), 'log generators', gens, '|H|', len(members), 'index over X_0', index,
              'sum of H', sum(members), flush=True)
        if with_periods:
            module['report'](level, tuple(row))
            sys.stdout.flush()
    print('# done', flush=True)


def must_refuse(name, action):
    try:
        action()
    except Refusal as reason:
        print('control', name, 'REFUSED as it must:', reason)
        return
    raise SystemExit('REFUSED: the control "%s" was accepted' % name)


def controls():
    must_refuse('level with a prime that is not 1 mod 3 (1727 = 11 * 157)', lambda: local_data(1727))
    must_refuse('level that is not squarefree (637 = 7 * 7 * 13)', lambda: local_data(637))
    must_refuse('level that is a prime (19)', lambda: local_data(19))
    primes, lengths, three, prime_to_three = local_data(1729)
    planted = span([(1, 1, 3)], lengths)
    if is_eligible(planted, lengths):
        raise SystemExit('REFUSED: a group with an element of exact order 3 at every prime was called eligible')
    must_refuse('group with an element of exact order 3 at every prime, given to the row builder',
                lambda: row_for(1729, primes, lengths, three, prime_to_three, planted))
    zero_projection = span([(0, 1, 1)], lengths)
    if is_eligible(zero_projection, lengths):
        raise SystemExit('REFUSED: a group with a zero projection was called eligible')
    print('control group with a zero projection: not eligible, as it must')
    subgroups = all_subgroups(lengths)
    count = sum(1 for g in subgroups if is_eligible(g, lengths))
    if (len(subgroups), count) != (50, 8):
        raise SystemExit('REFUSED: at level 1729 the counts are %d subgroups, %d eligible; expected 50 and 8' % (len(subgroups), count))
    print('control level 1729: 50 subgroups of the 3-Sylow subgroup, 8 eligible')
    print('STATUS=PASS')


def main(argv):
    try:
        if argv[1:] == ['controls']:
            controls()
        elif len(argv) == 2 and argv[1].isdigit():
            run(int(argv[1]), True)
        elif len(argv) == 3 and argv[1].isdigit() and argv[2] == 'list':
            run(int(argv[1]), False)
        else:
            fail('usage')
    except Refusal as reason:
        print('REFUSED: %s' % reason)
        sys.exit(1)


main(sys.argv)
