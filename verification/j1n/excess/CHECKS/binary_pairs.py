"""Table and direct tests of the two-prime binary carry and its axis signs."""

from collections import Counter
from csv import DictReader
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PQ = run_path(str(HERE / 'carry.py'))
SF = PQ['SF']
need = SF['need']


def refute(mutate=False):
    def rows(path):
        with path.open() as source:
            return list(DictReader(source, delimiter='\t'))
    survey = rows(HERE / 'data/survey.tsv')
    need(len(survey) == 4446 and {row['E'] for row in survey} == {'-', '2', '3'}, 'wrong survey')
    selected = {(int(row['N']), row['H_generators'].removeprefix('-1,')) for row in survey if row['E'] == '2'}
    need(len(selected) == 41, 'incorrect census of binary rows')
    selected.update(((697, '3'), (1040, '83,187,203')))
    geometric = rows(HERE / 'outputs/principal.normal.tsv') + rows(HERE / 'outputs/principal.extended.normal.tsv')
    seen = set()
    for row in geometric:
        key = int(row['N']), row['gens_plus_sign']
        if key not in selected:
            continue
        need(key not in seen, 'duplicate geometric row')
        seen.add(key)
        terms = [tuple(map(int, term.split(':')[1:])) for term in row['p:A:image_delta:stable:F/stable'].split(';')
                 if term.startswith('2:')]
        need(len(terms) == 1, 'missing geometric binary data')
        size, moving, stable, index = terms[0]
        if mutate and key[0] == 697:
            stable *= 2
        need(size == moving * stable and index == 1 and row['verdict'] == 'EQUAL', 'fixed/stable count fails')
    need(seen == selected, 'missing target row')
    return len(seen)


def crt(first, second, primes):
    left, right = primes
    return first + left * ((second - first) * pow(left, -1, right) % right)


def two_part(number):
    return number & -number


def scalar(prime, order):
    return next(value for value in range(1, prime) if pow(value, order, prime) == 1 and
                pow(value, order // 2, prime) == prime - 1)


def all_groups(primes):
    left, right = primes
    seen = set()
    for first in range(1, two_part(left - 1).bit_length()):
        for second in range(1, two_part(right - 1).bit_length()):
            left_order, right_order = 2**first, 2**second
            front, back = scalar(left, left_order), scalar(right, right_order)
            for depth in range(min(first, second) + 1):
                common = 2**depth
                for twist in range(1, max(2, common), 2):
                    if (left_order // 2 - twist * (right_order // 2)) % common:
                        continue
                    gens = (crt(pow(front, twist, left), back, primes), crt(pow(front, common, left), 1, primes))
                    group = SF['generate'](left * right, gens)
                    need(left * right - 1 in group and len(group) * common == left_order * right_order,
                         'Goursat group size')
                    need(group not in seen, 'duplicate residue group')
                    seen.add(group)
                    yield group, gens


def rational_labels(level, group, generators, primes):
    gens = [-1, *generators]
    eligible = {(weight % 4, bits) for weight, bits in PQ['allowed_labels'](level, group, gens)}
    local = []
    for prime in primes:
        size = len({min(unit % prime, -unit % prime) for unit in group})
        bits = sum((pow(unit, size, prime) == prime - 1) << index for index, unit in enumerate(gens))
        local.append((size, bits))
    relations = {(weight % 4, bits) for weight, bits in PQ['subgroup'](local)}
    need(relations <= eligible, 'invalid rational relation')
    excess, rem = divmod(len(eligible), len(relations))
    need(not rem, 'binary excess nonintegral')
    pure_sign = len({bits for weight, bits in eligible if not weight}) // len({bits for weight, bits in relations if not weight})
    return local, eligible, relations, excess, pure_sign


def pure_mass(prime, other, table, order, folded, reverse):
    scalars = set(range(1, (prime + 1) // 2))
    shifts = Counter((table[(value * pow(other, -1, prime)) % prime] - table[value]) % order for value in scalars)
    result = 0
    for shift, count in shifts.items():
        copies, rem = divmod(count, folded)
        need(not rem, 'grade shift not constant on scalar orbits')
        if shift:
            step = order - shift if reverse else shift
            result -= copies * (folded + (prime - 1) * (folded // order) * step)
    return result


def direct_carry(primes, group, generators, order, tables, local, eligible, relations, mutation=None):
    left, right = primes
    level = left * right
    targets = set([level - 1, *generators]) | {unit for unit in group if any(unit % prime == 1 for prime in primes)}
    phases = dict.fromkeys(targets, 0)
    weights = [0, 0, 0]
    for horizontal in range(level // 2 + 1):
        common = gcd(level, horizontal)
        length = level // common
        for vertical in range(common) if horizontal else range(1, level // 2 + 1):
            grades = [PQ['grade']((horizontal, vertical), prime, table) for prime, table in zip(primes, tables)]
            if None not in grades:
                entry = ((grades[1] % order) - (grades[0] % order)) // order
                category = 2
            else:
                category = int(grades[0] is None)
                scale = pow(primes[1 - category], -1, primes[category])
                after = PQ['grade']((horizontal * scale, vertical * scale), primes[category], tables[category])
                entry = ((1 - 2 * category) * ((after % order) - (grades[category] % order))) // order
            if entry:
                need(entry == -1, 'nonbinary floor')
                weights[category] += entry * length
                if length % 2:
                    for unit in targets:
                        before = horizontal or vertical
                        after = before * (unit if horizontal else pow(unit, -1, level)) % level
                        phases[unit] ^= (before - after) % 2
    folded = [size for size, _ in local]
    predicted = [pure_mass(prime, primes[1 - index], tables[index], order, folded[index], bool(index))
                 for index, prime in enumerate(primes)]
    left_fibre, right_fibre = ((prime**2 - 1) // (2 * order) for prime in primes)
    predicted.append(-left_fibre * right_fibre * order * (order - 1))
    need(weights == predicted and not weights[2] % 4, 'mixed or pure weight count fails')
    need(all(weights[index] % size == 0 for index, size in enumerate(folded)), 'incorrect local divisibility')
    if mutation == 'axis':
        bad = next(unit for unit in sorted(targets) if unit != 1 and unit % left == 1)
        phases[bad] ^= 1
    for unit in targets:
        for index, prime in enumerate(primes):
            if unit % primes[1 - index] == 1:
                expected = pow(unit, weights[index], prime)
                need(expected in (1, prime - 1) and phases[unit] == int(expected != 1), 'pure-axis sign fails')
    gens = [level - 1, *generators]
    raw = sum(phases[unit] << index for index, unit in enumerate(gens))
    residual = raw
    for index, (size, bits) in enumerate(local):
        if (weights[index] // size) % 2:
            residual ^= bits
    need(residual in (0, local[0][1]) and local[0][1] == local[1][1], 'adjusted sign not on the cyclic quotient')
    need((sum(weights) % 4, raw) in eligible and (sum(weights) % 4, raw) in relations,
         'actual signed carry contributes a binary relation')
    return tuple(weights), residual


def analyze(primes, group, generators, mutation=None):
    level = primes[0] * primes[1]
    local, eligible, relations, excess, pure_sign = rational_labels(level, group, generators, primes)
    signed, tables = PQ['graded'](level, group, primes, True)
    unsigned = PQ['graded'](level, group, primes, False)
    independent_signs = crt(primes[0] - 1, 1, primes) in group
    need(unsigned == (1 if independent_signs else 2) * signed, 'unsigned index check fails')
    if not independent_signs or primes[0] == 3:
        need(excess == 1, 'cyclic Sylow or 3q has binary excess')
    if independent_signs and signed > 1:
        data = direct_carry(primes, group, generators, signed, tables, local, eligible, relations, mutation)
    else:
        data = None
    return excess, pure_sign, signed, unsigned, data


def named(level, generators):
    full = SF['generate'](level, (-1, *generators))
    odd = len(full) // two_part(len(full))
    gens = tuple(pow(unit, odd, level) for unit in generators)
    return analyze(SF['prime_divisors'](level), SF['generate'](level, (-1, *gens)), gens)


def reject(reason, action):
    try:
        action()
    except ValueError as error:
        need(str(error) == reason, 'wrong rejection')
        print('REJECT', error)
    else:
        raise ValueError('accepted planted defect')


if __name__ == '__main__':
    print('period test:', refute(), 'keyed binary rows; fixed/stable index 1')
    reject('fixed/stable count fails', lambda: refute(True))
    counts = Counter()
    for level in range(15, 401, 2):
        primes = SF['prime_divisors'](level)
        if len(primes) == 2 and primes[0] * primes[1] == level:
            for group, generators in all_groups(primes):
                excess, sign, signed, unsigned, data = analyze(primes, group, generators)
                counts['groups'] += 1
                counts['cyclic unequal lift indices'] += unsigned != signed
                counts['actual carries tested'] += bool(data)
                counts['nontrivial rational excess'] += excess > 1
    print('odd squarefree pairs through 400:', dict(counts))
    for level, generators, expected in ((85, (2,), 2), (697, (3,), 4), (949, (33,), 2), (7081, (44,), 4)):
        result = named(level, generators)
        need(result[0] == expected, 'calibration excess mismatch')
        print('named Sylow', level, generators, result)
    primes = (17, 97)
    group, gens = next((group, gens) for group, gens in all_groups(primes) if len(group) == 128 and
                       {len({unit % prime for unit in group}) for prime in primes} == {16})
    result = analyze(primes, group, gens)
    need(result[:4] == (2, 2, 2, 2), 'missing weight-zero diagnostic')
    print('pure-sign test', 17 * 97, gens, result)
    rows, eligible, relations, _, _ = rational_labels(1649, group, gens, primes)
    need((0, 4) in eligible - relations and gens == (105, 1165), 'lost explicit pure-axis witness')
    order, tables = PQ['graded'](1649, group, primes, True)
    for prime, table in zip(primes, tables):
        remaining = set(table)
        offset = 0
        while remaining:
            start = min(remaining)
            orbit = {unit * start % prime for unit in group}
            remaining.difference_update(orbit)
            for value in orbit:
                table[value] = (table[value] + offset) % order
            offset += 1
    shifted = direct_carry(primes, group, gens, order, tables, rows, eligible, relations)
    print('PASS shifted grade origins at 1649:', shifted)
    reject('pure-axis sign fails', lambda: analyze(primes, group, gens, 'axis'))
    reference = PQ['row'](17 * 97, gens)
    need(reference[0:2] == (2, 2) and reference[6:8] == (True, 1), 'full character reference disagrees')
    print('PASS full character enumerator at 1649:', reference[2:8])
    small = (5, 13)
    group = SF['generate'](65, (57, 14))
    rows, eligible, _, _, _ = rational_labels(65, group, (57, 14), small)
    need(rows[0] == rows[1] and rows[0][0] == 2 and any(unit**2 % 65 == 64 for unit in group),
         'missing elliptic diagnostic')
    reject('forbidden elliptic sign', lambda: need((0, rows[0][1]) in eligible, 'forbidden elliptic sign'))
    group = SF['generate'](65, (57,))
    signed = PQ['graded'](65, group, small, True)[0]
    unsigned = PQ['graded'](65, group, small, False)
    need((signed, unsigned) == (2, 4), 'lost cyclic diagnostic')
    reject('false equality of integral lift indices', lambda: need(signed == unsigned, 'false equality of integral lift indices'))
