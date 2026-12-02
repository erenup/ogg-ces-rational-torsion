"""Local residue classification of intermediate excess, with a separate signed-lattice replay."""

import argparse
from collections import Counter
from contextlib import redirect_stdout
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
for source, digest in (
    ('signed_presentation.py', '8f4e662ae673fb6e061955e92f353c3a747001f748a04dd7551feeb5fa03c1ff'),
    ('jh_integer.py', '86baba111ac03f9f20398ab8a4d30f0283b1b9cf3541aab9bdd74e26b700c828'),
    ('least_levels.py', 'fc51a497f6e0b122f8d6d75763f2aceec49c91cb1d406268d591388483ee9976'),
):
    if sha256((HERE / source).read_bytes()).hexdigest() != digest:
        raise ValueError('reference library changed: ' + source)
REFERENCE = run_path(str(HERE / 'signed_presentation.py'))
PRIMARY = run_path(str(HERE / 'least_levels.py'))
need = REFERENCE['need']


@lru_cache(None)
def factor(value):
    parts = []
    prime = 2
    while prime * prime <= value:
        depth = 0
        while value % prime == 0:
            value //= prime
            depth += 1
        if depth:
            parts.append((prime, depth))
        prime += 1
    if value > 1:
        parts.append((value, 1))
    return tuple(parts)


@lru_cache(None)
def units(level):
    return tuple(unit for unit in range(level) if gcd(unit, level) == 1)


class Characters:
    def __init__(self, level, group, prime):
        self.prime = prime
        self.powers = frozenset(pow(unit, prime, level) for unit in group)
        self.codes = dict.fromkeys(self.powers, 0)
        self.basis = []
        for unit in group:
            if unit in self.codes:
                continue
            scale = prime**len(self.basis)
            self.basis.append(unit)
            known = tuple(self.codes.items())
            for idx in range(1, prime):
                for old, value in known:
                    dest = old * pow(unit, idx, level) % level
                    need(dest not in self.codes, 'dependent power-quotient basis')
                    self.codes[dest] = value + scale*idx
        self.size = prime**len(self.basis)
        need(len(self.codes) == len(group) == self.size * len(self.powers), 'incomplete character coordinates')

    def at(self, number, unit):
        value = self.codes[unit]
        if self.prime == 2:
            return (number & value).bit_count() % 2
        total = 0
        while value and number:
            total += (value % self.prime) * (number % self.prime)
            value //= self.prime
            number //= self.prime
        return total % self.prime

    def word(self, number, gens):
        return ''.join(str(self.at(number, unit)) for unit in gens)

    def identify(self, function):
        number = sum(self.prime**idx * function(unit) for idx, unit in enumerate(self.basis))
        need(all(self.at(number, unit) == function(unit) for unit in self.codes), 'local transfer is not this character')
        return number


def transfer(modulus, unit, size, forget_carry=False):
    if modulus % 2:
        residue = pow(unit, size, modulus)
        need(residue in (1, modulus-1), 'odd transfer not a sign')
        return int(residue != 1)
    if modulus == 2:
        return (unit-1)//2 % 2
    residue = pow(unit, size, 2*modulus)
    need(residue in (1, 2*modulus-1, modulus+1, modulus-1), 'binary norm not over a sign')
    if forget_carry:
        return int(residue % modulus != 1)
    return int(residue in (2*modulus-1, modulus+1))


def plus(first, second):
    return ((first[0]+second[0]) % 4, first[1] ^ second[1])


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def binary_type(chars, minus, roots, rows):
    dimension = len(chars.basis)
    if roots:
        constraint_rank = rank([chars.codes[minus], *(chars.codes[unit] | (1 << dimension) for unit in roots)])
    else:
        constraint_rank = 0
    low_rank = rank([(char << 1) | (weight % 2) for weight, char in rows])
    carry = 1 if any(weight % 2 for weight, _ in rows) else (
        rank([(char << 1) | (weight//2 % 2) for weight, char in rows])-low_rank)
    size_log = dimension+1-constraint_rank-low_rank-carry
    fourth = int(not roots and chars.codes[minus] != 0 and not carry)
    need(carry in (0, 1) and size_log >= 2*fourth, 'impossible residue ranks')
    return [2]*(size_log-2*fourth) + [4]*fourth


def local(level, group, mutation=''):
    parts = factor(level)
    chars = Characters(level, group, 2)
    minus = (-1) % level
    roots2 = tuple(unit for unit in group if (unit**2+1) % level == 0)
    roots3 = tuple(unit for unit in group if (unit**2+unit+1) % level == 0)
    if level < 5:
        roots2 = roots3 = ()
    cuspmod = prod(prime**((depth+1)//2) for prime, depth in parts)
    cusps = tuple(unit for unit in group if (unit-1) % cuspmod == 0)
    divisors = [prime for prime, _ in parts if prime != 2]
    divisors += [2**idx for idx in range(1, dict(parts).get(2, 0))]
    boundaries = {(0, 0)}
    rows = []
    local_sizes = {}
    for divisor in divisors:
        size = len({min(unit % divisor, -unit % divisor) for unit in group})
        local_sizes[divisor] = size
        char = chars.identify(lambda unit: transfer(divisor, unit, size, mutation == 'carry'))
        row = size % 4, char
        rows.append(row)
        shifts = {(0, 0), row, plus(row, row), plus(plus(row, row), row)}
        boundaries = {plus(old, shift) for old in boundaries for shift in shifts}
    unrestricted = {(weight, char) for weight in range(4) for char in range(chars.size)
                    if chars.at(char, minus) == weight % 2}
    numerator = {point for point in unrestricted if mutation == 'no-elliptic' or not roots2 or
                 (point[0] % 2 == 0 and all(chars.at(point[1], unit) == point[0]//2 for unit in roots2))}
    need(boundaries <= numerator, 'a local norm fails central or elliptic descent')
    if level < 5:
        boundaries = numerator
    cosets = {}
    for point in sorted(numerator):
        if point not in cosets:
            cosets.update({plus(point, row): point for row in boundaries})
    need(set(cosets) == numerator, 'incomplete norm cosets')
    reps = sorted(set(cosets.values()))
    doubled = {cosets[plus(point, point)] for point in reps}
    need(len(doubled) in (1, 2) and len(reps).bit_count() == 1, 'invalid binary type')
    fourth = len(doubled)-1
    primary = [2]*(len(reps).bit_length()-1-2*fourth) + [4]*fourth
    if level >= 5:
        need(primary == binary_type(chars, minus, () if mutation == 'no-elliptic' else roots2, rows),
             'rank-only invariant factors disagree with labelled cosets')
        if not mutation:
            need(bool(roots2) == (chars.codes[minus] == 0), 'minus-square test disagrees with roots')
            if roots2:
                shifted = [chars.codes[unit] | chars.size for unit in roots2]
                need(rank(shifted) == 1+rank([chars.codes[unit] for unit in group if (unit*unit-1) % level == 0]),
                     'two-torsion rank disagrees with elliptic rows')
            if level % 4 == 0:
                binary_mod = level & -level
                def principal(unit):
                    return unit if unit % 4 == 1 else -unit
                step = gcd(binary_mod, *(principal(unit)-1 for unit in group))
                extra = 0 if step == binary_mod else chars.identify(lambda unit: (principal(unit)-1)//step % 2)
                lower_sign = chars.identify(lambda unit: (unit-1)//2 % 2)
                signs = [char ^ (lower_sign if weight % 2 else 0) for divisor, (weight, char) in zip(divisors, rows) if divisor % 2]
                dimension = len(chars.basis)-1-rank([extra, *signs])
                need(dimension >= 0 and primary == [2]*dimension, '4-divisible shortcut disagrees with residue quotient')
    cubic_raw = level >= 5 and level % 2 == 1 and level % 9 != 0 and (mutation == 'skip-cubic-local' or all(
        local_sizes[prime] % 3 == 0 for prime, _ in parts if prime not in (2, 3)))
    cubic = int(cubic_raw and (not roots3 or mutation == 'no-elliptic'))
    proper = {cosets[point] for point in numerator if point[0] == 0 and
              (mutation == 'skip-cusp' or all(chars.at(point[1], unit) == 0 for unit in cusps))}
    raw_size = (len(unrestricted)//len(boundaries)) * (3 if cubic_raw else 1)
    return chars, roots2, roots3, cusps, cosets, reps, proper, primary, cubic, raw_size


def invariant_factors(binary, cubic):
    factors = list(binary)
    if cubic:
        if factors:
            factors[-1] *= 3
        else:
            factors.append(3)
    return tuple(factors)


def separated(values, sep=','):
    return sep.join(map(str, values)) or '-'


def character_field(level, group, chars, gens):
    ambient = {pow(unit, chars.prime, level) for unit in units(level)}
    overlap = ambient.intersection(group)
    all_chars = Characters(level, units(level), chars.prime)
    extended = {all_chars.word(idx, gens) for idx in range(all_chars.size)}
    restrictions = {chars.word(idx, gens) for idx in range(chars.size) if all(chars.at(idx, unit) == 0 for unit in overlap)}
    need(restrictions == extended, 'ambient extension criterion disagrees with restrictions')
    return separated(sorted(chars.word(idx, gens) + (':R' if chars.word(idx, gens) in extended else ':N')
                            for idx in range(chars.size)))


def group_power_field(level, gens, chars):
    generators = sorted({pow(unit, chars.prime, level) for unit in gens} - {1 % level})
    generated = {1 % level}
    for unit in generators:
        old = tuple(generated)
        value = unit
        while value not in generated:
            generated.update(value*member % level for member in old)
            value = value * unit % level
    need(generated == chars.powers, 'incomplete generators of power subgroup')
    return f'{len(chars.powers)}:{separated(generators)}'


@lru_cache(None)
def parabolic_residues(level):
    divisors = [1]
    for prime, depth in factor(level):
        divisors = [divisor * prime**power for divisor in divisors for power in range(depth+1)]
    residues = set()
    for top in divisors:
        width = level//gcd(top*top, level)
        step = top*width
        residues.update((1-multiple*step) % level for multiple in range(level//gcd(step, level)))
    return residues


def compare(level, deck, gens, result, factors):
    chars, _, _, cusps, cosets, reps, proper, _, cubic, raw = result
    fixed_cusps = set(chars.codes).intersection(parabolic_residues(level))
    need(set(cusps) == fixed_cusps, 'parabolic cusp widths disagree with the nilpotent test')
    h1, excess, relations, lattice, actual_gens = REFERENCE['presentation'](level, deck)
    need(tuple(excess) == factors and prod(h1) == raw, f'signed-lattice disagreement at {level} {gens}: {h1},{excess} vs {raw},{factors}')
    if not factors:
        return
    need(tuple(gens) == actual_gens and level >= 6, 'unexpected nonzero group')
    reduced = REFERENCE['reduce_row']
    zero = tuple(reduced([0]*(2+len(gens)), relations))
    known = {}
    for weight, char in cosets:
        for third in range(3 if cubic else 1):
            total = (9*weight+4*third) % 12
            bits = [(chars.at(char, unit) + total * sum(entry*((unit*index)//level) for index, entry in
                     enumerate((3, -3, 1), 1))) % 2 for unit in gens]
            row = [total, 0, *bits]
            REFERENCE['integral'](REFERENCE['coordinates'](row, lattice))
            image = tuple(reduced(row, relations))
            label = (cosets[(weight, char)], third)
            need(label not in known or known[label] == image, 'local norm classes not well-defined in reference')
            known[label] = image
    need(len(set(known.values())) == len(known) == prod(factors) and known[((0, 0), 0)] == zero,
         'local representatives fail independent separation')
    ref_proper = set()
    for char in range(chars.size):
        if chars.at(char, (-1) % level) or any(chars.at(char, unit) for unit in fixed_cusps):
            continue
        row = [0, 0, *(chars.at(char, unit) for unit in gens)]
        if all(value.denominator == 1 for value in REFERENCE['coordinates'](row, lattice)):
            ref_proper.add(tuple(reduced(row, relations)))
    need(ref_proper == {known[(rep, 0)] for rep in proper}, 'proper-kernel class mismatch')


def controls():
    cases = ((8, (3,), 'carry'), (17, (3,), 'no-elliptic'), (7, (2,), 'no-elliptic'),
             (35, (2,), 'skip-cubic-local'), (80, (3, 13), 'skip-cusp'))
    for level, generators, mutation in cases:
        deck = REFERENCE['generated'](level, generators)
        gens = REFERENCE['generators_of'](level, deck)
        group = tuple(sorted(set(deck) | {-unit % level for unit in deck}))
        for altered in ('', mutation):
            result = local(level, group, altered)
            try:
                compare(level, deck, gens, result, invariant_factors(result[7], result[8]))
            except ValueError as error:
                need(altered == mutation and str(error).startswith(('signed-lattice disagreement', 'proper-kernel class mismatch')),
                     'unrelated failure in negative control')
            else:
                need(not altered, 'mutated computation escaped independent check')
        print(f'N={level}, generators={separated(gens)}: detected {mutation}')
    print('All five mutations rejected; all five original inputs pass.')


def combine(moduli, entries):
    modulus = prod(moduli)
    return sum(value * (modulus//part) * pow(modulus//part, -1, part) for part, value in zip(moduli, entries)) % modulus


def element(prime, order):
    return next(unit for unit in range(1, prime) if pow(unit, order, prime) == 1 and all(
        pow(unit, order//divisor, prime) != 1 for divisor, _ in factor(order)))


def examples():
    cases = []
    for primes, cubic in [((3, 5, 13, 17), False), ((3, 13, 37), True)]:
        rows = [[-1 if idx == place else 1 for idx in range(len(primes))] for place in range(len(primes))]
        rows.append([1, *(element(prime, 4) for prime in primes[1:])])
        if cubic:
            rows.append([1, element(13, 3), element(37, 9)])
        cases.append((primes, rows, (6,) if cubic else (2, 2), 2 if cubic else 4))
    primes = (17, 41, 73)
    roots = [element(prime, 8) for prime in primes]
    cases.append((primes, [(roots[0], 1, roots[2]), (1, roots[1], roots[2])], (4,), 1))
    for primes, rows, expected, proper_size in cases:
        level = prod(primes)
        deck = REFERENCE['generated'](level, [combine(primes, row) for row in rows])
        gens = REFERENCE['generators_of'](level, deck)
        group = tuple(sorted(set(deck) | {-unit % level for unit in deck}))
        result = local(level, group)
        factors = invariant_factors(result[7], result[8])
        compare(level, deck, gens, result, factors)
        need((factors, len(result[6])) == (expected, proper_size), 'higher calibration disagreement')
        print(f'N={level}, folded generators={separated(gens)}, deck order={len(deck)}, E={factors}, proper image order={proper_size}')


def one_pair(level, generators, reference, mutation=''):
    need(level > 0 and all(gcd(unit, level) == 1 for unit in generators), 'expected a positive level and unit generators')
    deck = REFERENCE['generated'](level, generators)
    group = tuple(sorted(set(deck) | {-unit % level for unit in deck}))
    result = local(level, group, mutation)
    chars, _, _, _, _, reps, proper, binary, cubic, _ = result
    factors = invariant_factors(binary, cubic)
    if reference:
        compare(level, deck, REFERENCE['generators_of'](level, deck), result, factors)
    print(f'N={level}, true generators={separated((-1, *generators))}, deck order={len(deck)}, E={factors}, proper image order={len(proper)}')
    for weight, char in reps:
        for third in range(3 if cubic else 1):
            word = chars.word(char, [(-1) % level, *(unit % level for unit in generators)])
            print(f'w={(9*weight+4*third)%12}, chi={word}, proper={int(third==0 and (weight,char) in proper)}')


HEADER = 'N factorization H_generators deck_order E local_images ell2_count:roots ell3_count:roots cusp_inertia H2_order:gens H3_order:gens quadratic cubic classes_w:chi:proper'.split()


def survey(limit, table=False, reference=False):
    counts, proper_counts = Counter(), Counter()
    if table:
        print(*HEADER, sep='\t')
    for level in range(1, limit+1):
        parts = factor(level)
        factored = '*'.join(str(prime) + (f'^{depth}' if depth > 1 else '') for prime, depth in parts) or '1'
        for deck in REFERENCE['subgroups'](level):
            gens = REFERENCE['generators_of'](level, deck)
            true_gens = ((-1) % level, *gens)
            group = tuple(sorted(set(deck) | {-unit % level for unit in deck}))
            result = local(level, group)
            chars, roots2, roots3, cusps, _, reps, proper, binary, cubic, _ = result
            factors = invariant_factors(binary, cubic)
            if reference:
                compare(level, deck, gens, result, factors)
            counts[factors] += 1
            if factors:
                proper_counts[len(proper)] += 1
            if not table:
                continue
            prefix = (level, factored, separated((-1, *gens)), len(deck), separated(factors))
            if not factors:
                print(*prefix, *(['-']*(len(HEADER)-len(prefix))), sep='\t')
                continue
            cubics = Characters(level, group, 3)
            index = len(units(level)) // len(group)
            images = ';'.join(f'{prime**depth}:{separated(sorted({unit % (prime**depth) for unit in group}))}'
                              for prime, depth in parts)
            records = [f'{(9*weight+4*third)%12}:{chars.word(char,true_gens)}:{int(third==0 and (weight,char) in proper)}'
                       for weight, char in reps for third in range(3 if cubic else 1)]
            print(*prefix, images, f'{len(roots2)*index}:{separated(roots2)}', f'{len(roots3)*index}:{separated(roots3)}',
                  separated(cusps), group_power_field(level, true_gens, chars), group_power_field(level, true_gens, cubics),
                  character_field(level, group, chars, true_gens), character_field(level, group, cubics, true_gens),
                  separated(records, ';'), sep='\t')
    if not table:
        print(f'N=1..{limit} groups={sum(counts.values())} types={sorted(counts.items())} '
              f'proper_image_orders_on_nonzero_rows={sorted(proper_counts.items())} reference={reference}')


def least_checks(rows):
    expected = {(1, 0, 0): (80, (3, 13), 1), (0, 0, 1): (133, (4,), 1), (0, 1, 0): (697, (3,), 1),
                (1, 0, 1): (949, (33,), 1), (2, 0, 0): (1040, (83, 187, 203), 2), (0, 1, 1): (7081, (44,), 1)}
    by_level = {}
    first = {}
    for row in rows:
        level = int(row[0])
        kind = () if row[4] == b'-' else tuple(map(int, row[4].split(b',')))
        by_level.setdefault(level, set()).add(kind)
        if kind == (2,):
            for label in row[-1].split(b';')[1:]:
                weight, _, flag = label.split(b':')
                category = 'compact sign' if flag == b'1' else 'noncompact sign' if weight == b'0' else 'nonconstant binary'
                first.setdefault(category, level)
        if kind == (3,):
            first.setdefault('cubic weight', level)
    need(first == {'noncompact sign': 80, 'nonconstant binary': 85, 'cubic weight': 133, 'compact sign': 195}, 'first class types changed')
    for level, expected_types in by_level.items():
        independent, _ = PRIMARY['types_at'](level)
        types = {invariant_factors([2]*twos+[4]*quartic, cubic) for twos, quartic, cubic in independent}
        need(types == expected_types, f'Sylow separation missed a type at {level}')
    print('True-subgroup and separate Sylow type sets agree at each level through 400.')
    print('Least noncompact constant sign 80; binary class with no constant representative 85; cubic class 133; nonzero compact image 195.')
    found, last, count = PRIMARY['first_levels'](expected, 7081)
    need(set(found) == set(expected) and last == 7081, 'incomplete minimum certificate')
    print(f'Least-level search up to {last}: {count} sign-containing binary subgroups evaluated; impossible remaining types excluded arithmetically.')
    for kind, (expected_level, expected_gens, expected_proper) in expected.items():
        level, generators = found[kind]
        deck = REFERENCE['generated'](level, generators)
        gens = REFERENCE['generators_of'](level, deck)
        group = tuple(sorted(set(deck) | {-unit % level for unit in deck}))
        result = local(level, group)
        factors = invariant_factors(result[7], result[8])
        need(level == expected_level and gens == expected_gens and len(result[6]) == expected_proper and
             factors == invariant_factors([2]*kind[0]+[4]*kind[1], kind[2]), 'unexpected first occurrence')
        compare(level, deck, gens, result, factors)
        print(f'First E={factors}: N={level}, folded generators={separated(gens)}, compact image order={len(result[6])}')


def verify(recorded_path):
    with StringIO() as output, redirect_stdout(output):
        survey(400, True, True)
        table = output.getvalue().encode('ascii')
    recorded = recorded_path.read_bytes()
    digest = sha256(table).hexdigest()
    need(table == recorded and digest == '4b6c7d5a84b7f6257ae2a5c0db9f83947af1e1b58e60b449b1d8be11402229d6', 'full labelled table changed')
    rows = [line.split(b'\t') for line in table.splitlines()[1:]]
    need(len(rows) == 4446 and all(len(row) == len(HEADER) for row in rows), 'row count or width changed')
    need(Counter(row[4] for row in rows) == {b'-': 4379, b'2': 41, b'3': 26}, 'census counts changed')
    flags = [label.rsplit(b':', 1)[1] for row in rows if row[4] != b'-' for label in row[-1].split(b';')[1:]]
    need(Counter(flags) == {b'0': 83, b'1': 10}, 'nonzero compact flags changed')
    print(f'All 4446 groups, N=1..400: trivial 4379, C2 41, C3 26. Table SHA-256 {digest}')
    print('Signed relations and open evaluations agree; all 93 nonzero classes separated, 10 with and 83 without a compact-kernel representative.')
    print('Cusp widths, ambient character restrictions, power subgroups and binary rank factors checked.')
    controls()
    examples()
    least_checks(rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=400)
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--table', action='store_true')
    action.add_argument('--controls', action='store_true')
    action.add_argument('--examples', action='store_true')
    action.add_argument('--verify', action='store_true')
    action.add_argument('--pair', type=int, nargs='+', metavar='INTEGER', help='level followed by true generators (global -1 is automatic)')
    parser.add_argument('--reference', action='store_true')
    parser.add_argument('--mutate', choices=('carry', 'no-elliptic', 'skip-cubic-local', 'skip-cusp'))
    parser.add_argument('--survey-file', type=Path)
    options = parser.parse_args()
    need(options.limit > 0, 'empty range')
    need(not options.mutate or (options.pair and options.reference), 'mutation requires a pair and independent reference comparison')
    need(options.survey_file is None or options.verify, 'alternate survey requires full verification')
    if options.pair:
        one_pair(options.pair[0], options.pair[1:], options.reference, options.mutate or '')
    elif options.verify:
        verify(options.survey_file or (HERE / 'survey.tsv'))
    elif options.controls or options.examples:
        need(not options.reference, 'tests include their own reference checks')
        (controls if options.controls else examples)()
    else:
        survey(options.limit, options.table, options.reference)
