"""Integral signed-unit descent on the effective deck group; no local norm rows."""

import argparse
import csv
import re
from ast import literal_eval
from collections import Counter, deque
from functools import cached_property
from hashlib import sha256
from math import gcd, prod
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def factors(number):
    result = {}
    divisor = 2
    while divisor * divisor <= number:
        while number % divisor == 0:
            result[divisor] = result.get(divisor, 0) + 1
            number //= divisor
        divisor += 1
    if number > 1:
        result[number] = 1
    return result


def bezout(left, right):
    first, second = (left, 1, 0), (right, 0, 1)
    while second[0]:
        quotient = first[0] // second[0]
        first, second = second, tuple(top - quotient * bottom for top, bottom in zip(first, second))
    check(first[0] == left * first[1] + right * first[2] == gcd(left, right), 'Bezout')
    return first


def add(left, right):
    return ((left[0] + right[0]) % 12, left[1] ^ right[1])


def times(point, integer):
    return (point[0] * integer % 12, point[1] if integer % 2 else 0)


ZERO = (0, 0)


def span_extend(span, point):
    if point in span:
        return span
    enlarged = set(span)
    for exponent in range(1, 13):
        shift = times(point, exponent)
        if shift in span:
            check(len(enlarged) == exponent * len(span), 'orbit relation index')
            return enlarged
        enlarged.update(add(old, shift) for old in span)
    raise ValueError('unbounded orbit relation')


class Level:
    def __init__(self, level):
        check(level >= 1, 'nonpositive level')
        self.level = level
        self.identity = 1 % level
        self.folded = tuple(min(residue, (-residue) % level) for residue in range(level))
        self.full = frozenset(self.folded[unit] for unit in range(level) if gcd(unit, level) == 1)
        self.primes = factors(level)
        divisors = [1]
        for prime, exponent in self.primes.items():
            divisors = [old * prime ** power for old in divisors for power in range(exponent + 1)]
        self.parabolic = {self.fold(1 + twist * step) for divisor in divisors
                          for step in [divisor * (level // gcd(divisor ** 2, level))]
                          for twist in range(level // gcd(step, level))}

    def fold(self, value):
        return self.folded[value % self.level]

    def generated(self, generators, seed=None):
        group = frozenset((self.identity,)) if seed is None else seed
        for generator in generators:
            check(gcd(generator, self.level) == 1, f'nonunit {generator} at {self.level}')
            if self.fold(generator) in group:
                continue
            joined = set(group)
            value = self.fold(generator)
            while value not in group:
                check(value not in joined, 'coset repetition before identity')
                joined.update(self.fold(value * base) for base in group)
                value = self.fold(value * generator)
            group = frozenset(joined)
        return group

    @cached_property
    def preference(self):
        def order(unit):
            size = len(self.full)
            for prime in factors(size):
                while size % prime == 0 and self.fold(pow(unit, size // prime, self.level)) == self.identity:
                    size //= prime
            return size
        return sorted(self.full, key=lambda unit: (-order(unit), -unit))

    def generators(self, group):
        known = frozenset((self.identity,))
        result = []
        for unit in self.preference:
            if known == group:
                break
            if unit in group and unit not in known:
                result.append(unit)
                known = self.generated((unit,), known)
        check(known == group, 'incomplete deck basis')
        return tuple(result)

    def cosets(self, group):
        todo = set(self.full - group)
        yield self.identity
        while todo:
            unit = min(todo)
            orbit = {self.fold(unit * element) for element in group}
            check(len(orbit) == len(group) and orbit <= todo, 'bad diamond coset')
            todo.difference_update(orbit)
            yield unit

    def subgroups(self):
        seed = frozenset((self.identity,))
        pending, seen = deque([seed]), {seed}
        while pending:
            group = pending.popleft()
            yield group
            primes = factors(len(self.full) // len(group))
            for unit in self.cosets(group):
                if unit == self.identity:
                    continue
                index = next((prime for prime in primes if self.fold(pow(unit, prime, self.level)) in group), None)
                if index is not None:
                    bigger = self.generated((unit,), group)
                    check(len(bigger) == index * len(group), 'non-prime index extension')
                    if bigger not in seen:
                        pending.append(bigger)
                        seen.add(bigger)
        check(self.full in seen, 'full subgroup missing')

    def true_group(self, group):
        return group | {(-unit) % self.level for unit in group}

    def lift(self, unit):
        head = unit if unit % 2 else unit + self.level
        tail = pow(head, -1, 2 * self.level)
        return (head, head * tail - 1, 1, tail)


def compose(left, right):
    head, side, low, tail = left
    top, edge, base, end = right
    return (head * top + side * base, head * edge + side * end,
            low * top + tail * base, low * edge + tail * end)


def inverse(matrix):
    head, side, low, tail = matrix
    check(head * tail - side * low == 1, 'bad matrix determinant')
    return (tail, -side, -low, head)


def eta_exponent(matrix):
    head, side, low, tail = matrix
    code = 0
    while low:
        quotient, remainder = divmod(head, low)
        code += quotient - 3
        head, side, low, tail = low, tail, -remainder, quotient * tail - side
    check(head == tail and abs(head) == 1, 'SL2 eta reduction')
    return (code + (6 if head < 0 else 0) + side * head) % 12


def linear(form, code):
    return (form & code).bit_count() % 2


class Signed:
    def __init__(self, ambient, group, mutation=None):
        self.ambient, self.group = ambient, group
        level, fold = ambient.level, ambient.fold
        self.level = level
        self.basis = ambient.generators(group)
        self.top_bit = 1 << len(self.basis)
        self.section = (-2, 5, -2) if level >= 6 else (-2, 3)
        self.forms = {ambient.identity: 0}
        self.raw = self.accepted = {ZERO}
        self.reduced = {ZERO: ZERO}
        self.compact = {ZERO}
        self.counts = (0, 0)
        self.type = ()
        if len(group) == 1:
            return
        check(level >= 5 and len(self.section) <= level // 2, 'bad potential support')
        square_mod = level * gcd(2, level)
        indices = tuple(range(1, len(self.section) + 1))
        moment = sum(coef * label ** 2 for label, coef in zip(indices, self.section))
        line = sum(coef * label for label, coef in zip(indices, self.section))
        check(sum(self.section) == 1 and moment % square_mod == 0 and line % 2 == 0, 'bad section')
        head = {unit: ambient.lift(unit)[0] for unit in group}

        def floor_sum(top, labels):
            return sum(coef * ((top * label) // level) for label, coef in zip(labels, self.section))

        base_floor = {unit: floor_sum(head[unit], indices) for unit in group}
        self.origin = tuple(base_floor[unit] for unit in self.basis)
        translated = [tuple(fold(unit * index) for index in indices) for unit in self.basis]
        edges, pending = set(), deque([ambient.identity])
        while pending:
            unit = pending.popleft()
            for position, generator in enumerate(self.basis):
                dest = fold(unit * generator)
                flip = (base_floor[unit] - floor_sum(head[unit], translated[position])) % 2
                step = self.forms[unit] ^ (1 << position) ^ (self.top_bit * flip)
                if dest not in self.forms:
                    self.forms[dest] = step
                    pending.append(dest)
                else:
                    edges.add(self.forms[dest] ^ step)
        check(set(self.forms) == group, 'incomplete effective cocycle graph')
        words = {parity: [word for word in range(self.top_bit)
                          if all(not linear(row, word | self.top_bit * parity) for row in edges)]
                 for parity in (0, 1)}
        self.raw = {(weight, word) for weight in range(12) for word in words[weight % 2]}
        unseen = set(range(1, level // 2 + 1))
        pivot, pivot_label, relations = square_mod, ZERO, {ZERO}
        for first in range(1, level // 2 + 1):
            if first not in unseen:
                continue
            orbit = {fold(first * unit) for unit in group}
            check(orbit <= unseen, 'overlapping column orbits')
            unseen.difference_update(orbit)
            weight = len(orbit)
            square = sum(label ** 2 for label in orbit) % square_mod
            word = sum(((weight * base_floor[unit] - sum((head[unit] * label) // level for label in orbit)) % 2) << position
                       for position, unit in enumerate(self.basis))
            if mutation == 'strip-boundary-sign':
                word = 0
            row = (weight % 12, word)
            common, alpha, beta = bezout(pivot, square)
            kernel_row = add(times(row, pivot // common), times(pivot_label, -(square // common)))
            relations = span_extend(relations, kernel_row)
            pivot_label = add(times(pivot_label, alpha), times(row, beta))
            pivot = common
        check(not unseen, 'omitted column orbit')
        fixed_step = square_mod // gcd(square_mod, *(value ** 2 - 1 for value in head.values()))
        check(pivot == fixed_step, f'unremoved fixed square: {pivot} != {fixed_step}')
        equations, roots = set(), [0, 0]
        true_group = ambient.true_group(group)
        for position, trace in enumerate((0, -1)):
            for residue in sorted(true_group):
                if (residue * (trace - residue) - 1) % level:
                    continue
                tail = trace - residue
                original = (residue, residue * tail - 1, 1, tail)
                for unit in ambient.cosets(group):
                    conj = ambient.lift(unit)
                    fixed = compose(compose(conj, original), inverse(conj))
                    top, side, _, end = fixed
                    check(side % level == 0 and top % level == residue and top + end == trace, 'bad elliptic conjugate')
                    eta = eta_exponent(fixed)
                    check(eta == (trace - 3) % 12, 'wrong conjugate eta character')
                    carry = floor_sum(top, indices) + (side // level) * (line + top * (moment // level))
                    equations.add(((eta + 6 * carry) % 12, self.forms[fold(top)]))
                    roots[position] += 1
        self.counts = tuple(roots)
        if mutation == 'ignore-open':
            equations.clear()
        self.accepted = {(weight, word) for weight, word in self.raw
                         if all((phase * weight + 6 * linear(form, word | self.top_bit * (weight % 2))) % 12 == 0
                                for phase, form in equations)}
        check(relations <= self.accepted, 'unit coboundary fails cocycle or open inertia')
        self.reduced = {}
        for point in sorted(self.accepted):
            if point not in self.reduced:
                coset = {add(point, rel) for rel in relations}
                check(coset <= self.accepted and coset.isdisjoint(self.reduced), 'bad signed coset')
                self.reduced.update(dict.fromkeys(coset, point))
        check(set(self.reduced) == self.accepted, 'incomplete signed quotient')
        parabolics = ambient.parabolic & group if mutation != 'ignore-cusps' else set()
        self.compact = {self.reduced[(weight, word)] for weight, word in self.accepted if weight == 0
                        and all(not linear(self.forms[unit], word) for unit in parabolics)}
        reps = set(self.reduced.values())
        check(all(self.reduced[times(point, len(group))] == ZERO for point in reps), 'deck norm does not annihilate')
        primary = []
        for prime, exponent in factors(len(reps)).items():
            counts = [sum(self.reduced[times(point, prime ** power)] == ZERO for point in reps)
                      for power in range(exponent + 1)]
            ranks = []
            for before, after in zip(counts, counts[1:]):
                rank = 0
                while before < after:
                    before *= prime
                    rank += 1
                check(before == after, 'non-primary torsion count')
                ranks.append(rank)
            check(ranks == sorted(ranks, reverse=True), 'nonmonotone primary ranks')
            primary.append([prime ** power for power in range(1, exponent + 1)
                            for _ in range(ranks[power - 1] - (ranks + [0])[power])])
        width = max(map(len, primary), default=0)
        self.type = tuple(prod(row[index] if index >= -len(row) else 1 for row in primary)
                          for index in range(-width, 0))
        check(prod(self.type) == len(reps), 'invariant factor size')

    def decode(self, weight, word, true_gens):
        check(0 <= weight < 12 and len(word) == len(true_gens) and set(word) <= {'0', '1'}, 'bad printed label')
        level = self.level
        signs, pending = {1 % level: 0}, deque([1 % level])
        while pending:
            residue = pending.popleft()
            for generator, bit in zip(true_gens, word):
                next_residue = residue * generator % level
                next_sign = signs[residue] ^ int(bit)
                if next_residue not in signs:
                    signs[next_residue] = next_sign
                    pending.append(next_residue)
                else:
                    check(signs[next_residue] == next_sign, 'not a true-group character')
        check(set(signs) == self.ambient.true_group(self.group) and signs[-1 % level] == weight % 2,
              'true sign not defined or central parity')
        value = sum(((signs[unit] + weight * floor) % 2) << index
                    for index, (unit, floor) in enumerate(zip(self.basis, self.origin)))
        check((weight, value) in self.reduced, 'printed label fails signed descent')
        return self.reduced[(weight, value)]


def compare(exact, row, generators):
    level = exact.level
    check(int(row['deck_order']) == len(exact.group), 'wrong deck order')
    expected = tuple(map(int, row['E'].split(','))) if row['E'] != '-' else ()
    check(exact.type == expected, f'closed {expected}; signed {exact.type}')
    if not expected:
        check(row['classes_w:chi:proper'] == '-', 'unexpected labels on zero row')
        return (0, 0)
    seen, flags = set(), []
    for printed in row['classes_w:chi:proper'].split(';'):
        weight, word, flag = printed.split(':')
        point = exact.decode(int(weight), word, generators)
        check(flag in ('0', '1') and (point in exact.compact) == bool(int(flag)), 'wrong projective flag')
        check(point not in seen, 'duplicate class in signed coordinates')
        seen.add(point)
        if point != ZERO:
            flags.append(int(flag))
    check(seen == set(exact.reduced.values()), 'printed classes omit a signed coset')
    for position, field in enumerate(('ell2_count:roots', 'ell3_count:roots')):
        count, roots = row[field].split(':')
        actual = {unit for unit in exact.ambient.true_group(exact.group)
                  if (unit ** 2 + position * unit + 1) % level == 0}
        check(int(count) == exact.counts[position] and actual == (set(map(int, roots.split(','))) if roots != '-' else set()),
              'wrong geometric elliptic fibres')
    return (len(flags) - sum(flags), sum(flags))


MINIMA = {697: ((3,), (4,), 1), 949: ((33,), (6,), 1), 1040: ((83, 187, 203), (2, 2), 2),
          7081: ((44,), (12,), 1)}


def single(level, generators, mutation=None):
    ambient = Level(level)
    return Signed(ambient, ambient.generated(generators), mutation)


def fmt(group_type):
    return 'x'.join(map(str, group_type)) or '1'


def census(table, bound, output):
    check(bound >= 400, 'comparison requires all levels to 400')
    with table.open(encoding='ascii', newline='') as stream:
        reader = csv.DictReader(stream, delimiter='\t')
        check(reader.fieldnames == 'N factorization H_generators deck_order E local_images ell2_count:roots ell3_count:roots cusp_inertia H2_order:gens H3_order:gens quadratic cubic classes_w:chi:proper'.split(), 'unexpected census schema')
        rows = list(reader)
    refs = {}
    for row in rows:
        level = int(row['N'])
        check(1 <= level <= 400 and row['H_generators'].split(',')[0] == '-1', 'table domain')
        refs.setdefault(level, []).append(row)
    check(set(refs) == set(range(1, 401)), 'table missing whole level')
    through_400, flags, minima, bad = Counter(), [0, 0], {}, []
    total, geometry, raw_open = 0, [0, 0], 0
    for level in range(1, bound + 1):
        ambient = Level(level)
        expected = {}
        for row in refs.get(level, []):
            generators = tuple(map(int, row['H_generators'].split(',')))
            key = ambient.generated(generators)
            check(key not in expected, f'duplicate H at {level}: {generators}')
            expected[key] = row, generators
        for group in ambient.subgroups():
            exact = Signed(ambient, group)
            total += 1
            if exact.type not in minima:
                minima[exact.type] = level
            if level > 400:
                continue
            for position, number in enumerate(exact.counts):
                geometry[position] += number
            raw_open += exact.raw != exact.accepted
            entry = expected.pop(group, None)
            if entry is None:
                bad.append((level, exact.basis, 'missing reference row'))
                continue
            row, generators = entry
            try:
                additions = compare(exact, row, generators)
            except ValueError as exc:
                bad.append((level, generators, str(exc)))
                continue
            through_400[exact.type] += 1
            flags = [first + second for first, second in zip(flags, additions)]
            if output:
                print(level, row['H_generators'], len(group), fmt(exact.type), len(exact.compact), *exact.counts,
                      sep='\t', file=output)
        bad.extend((level, record[1], 'extra reference row') for record in expected.values())
    check(not bad, f'disagreements ({len(bad)}): {bad}')
    check(sum(through_400.values()) == len(rows) == 4446 and through_400 == {(): 4379, (2,): 41, (3,): 26}, 'census totals')
    check(flags == [83, 10], 'nonzero compact flags')
    check(sha256(table.read_bytes()).hexdigest() == '4b6c7d5a84b7f6257ae2a5c0db9f83947af1e1b58e60b449b1d8be11402229d6',
          'reference table metadata or ordering changed')
    print(f'N=1..400: {len(rows)} groups; {sorted(through_400.items())}; disagreements=0; noncompact/compact labels={flags}')
    print(f'Geometric elliptic lifts (nonidentity covers)={geometry}; rows changed by open evaluations={raw_open}')
    print(f'N=1..{bound} (inclusive), no level or subgroup sieve: {total} groups; first exact types={sorted(minima.items())}')
    if bound >= 1040:
        for level, (_, target, _) in MINIMA.items():
            if level <= bound:
                check(minima.get(target) == level, f'wrong least level for {target}: {minima.get(target)}')


def extra(path):
    cases = {level: gens for level, (gens, _, _) in MINIMA.items()}
    cases.update({512: (5,), 625: (2,), 729: (2,), 1197: (10,), 399: (4,), 35: (2,), 17: (3,),
                  7: (2,), 1280: (3, 13), 1394: (3,), 464: (17,), 45: (4,)})
    records = {}
    for line in path.read_text(encoding='ascii').splitlines():
        if line.startswith('N='):
            match = re.fullmatch(r'N=(\d+), true generators=([-\d,]+), deck order=(\d+), E=(\([\d, ]*\)), proper image order=(\d+)', line)
            check(match is not None, f'invalid pair header: {line}')
            level = int(match[1])
            gens = tuple(map(int, match[2].split(',')))
            check(level not in records and gens == (-1, *cases[level]), f'wrong pair key: {line}')
            labels = []
            records[level] = (gens, int(match[3]), literal_eval(match[4]), int(match[5]), labels)
        else:
            match = re.fullmatch(r'w=(\d+), chi=([01]+), proper=([01])', line)
            check(match is not None and records, f'invalid pair label: {line}')
            labels.append((int(match[1]), match[2], int(match[3])))
    check(set(records) == set(cases), 'missing extra case')
    for level, gens in cases.items():
        exact = single(level, gens)
        keys, size, target, proper, labels = records[level]
        check((len(exact.group), exact.type, len(exact.compact)) == (size, target, proper), f'group/flag mismatch: {level}, {gens}')
        if level in MINIMA:
            check((gens, exact.type, proper) == MINIMA[level], f'least-level witness: {level}, {gens}')
        seen = set()
        for weight, word, flag in labels:
            point = exact.decode(weight, word, keys)
            check(point not in seen and flag == int(point in exact.compact), f'coset/flag mismatch: {level}, {gens}')
            seen.add(point)
        check(seen == set(exact.reduced.values()), f'omitted coset: {level}, {gens}')
        print(f'{"witness" if level in MINIMA else "clause"} {level} {gens}: E={fmt(exact.type)}, compact={proper}, |G|={size}, elliptic={exact.counts}')
    print(f'{len(cases)} external pairs compared class-by-class; disagreements=0')


def minimum_twelve():
    levels = []
    total = hits = 0
    for level in range(1, 7082):
        primes = factors(level)
        if len(primes) < 2 or any(prime % 12 != 1 for prime in primes):
            continue
        levels.append(level)
        ambient = Level(level)
        count = 0
        for group in ambient.subgroups():
            count += 1
            exact = Signed(ambient, group)
            if any(number % 12 == 0 for number in exact.type):
                check(level == 7081, f'earlier twelve found: {level}, {exact.basis}, {exact.type}')
                hits += 1
        print(f'N={level}: {count} groups', flush=True)
        total += count
    check(len(levels) == 32 and hits > 0, 'incomplete twelve range or missing witness')
    print(f'1..7081: {len(levels)} eligible non-prime-powers, {total} complete subgroups; first 12-factor at 7081 ({hits} groups)')


def controls():
    for name, level, gens, comparison in [('ignore-open', 7, (2,), ()), ('ignore-open', 17, (3,), ())]:
        check(single(level, gens).type == comparison and single(level, gens, name).type != comparison,
              f'undetected open mutation {level}')
        print(f'REJECT {name} at {level} {gens}')
    base = single(80, (3, 13))
    check(len(base.compact) == 1 and len(single(80, (3, 13), 'ignore-cusps').compact) > 1, 'undetected cusp mutation')
    print('REJECT omitted cusp inertia at 80')
    try:
        mutant = single(195, (8, 47), 'strip-boundary-sign')
    except ValueError as error:
        check(str(error) == 'unit coboundary fails cocycle or open inertia', f'unrelated rejection: {error}')
    else:
        baseline = single(195, (8, 47))
        check(mutant.reduced != baseline.reduced or mutant.compact != baseline.compact, 'undetected unsigned boundaries')
    print('REJECT stripped invariant-unit signs at 195')
    row = {'deck_order': '8', 'E': '2', 'classes_w:chi:proper': '0:000:1;0:010:1'}
    try:
        compare(base, row, (-1, 3, 13))
    except ValueError as error:
        check(str(error) == 'wrong projective flag', f'unrelated planted flag failure: {error}')
    else:
        raise ValueError('accepted a false projective flag at 80')
    print('REJECT planted projective flag at 80')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument('--table', type=Path)
    modes.add_argument('--pair', type=int, nargs='+')
    modes.add_argument('--controls', action='store_true')
    modes.add_argument('--extras', action='store_true')
    modes.add_argument('--minimum-twelve', action='store_true')
    parser.add_argument('--external', type=Path, default=Path(__file__).with_name('r25_external_pairs.out'))
    parser.add_argument('--through', type=int, default=400)
    parser.add_argument('--rows', type=Path)
    args = parser.parse_args()
    check(args.rows is None or args.table is not None, 'rows requires table')
    if args.table:
        if args.rows:
            check(args.rows.resolve() != args.table.resolve(), 'cannot overwrite reference')
            with args.rows.open('w', encoding='ascii', newline='\n') as output:
                print('N\tH_generators\tdeck_order\tE\tcompact_order\tell2\tell3', file=output)
                census(args.table, args.through, output)
        else:
            census(args.table, args.through, None)
        print('comparison table SHA256', sha256(args.table.read_bytes()).hexdigest())
    elif args.pair:
        result = single(args.pair[0], args.pair[1:])
        print(f'{args.pair}: E={fmt(result.type)}, compact={len(result.compact)}, elliptic={result.counts}')
    elif args.controls:
        controls()
    elif args.minimum_twelve:
        minimum_twelve()
    else:
        extra(args.external)


if __name__ == '__main__':
    main()
