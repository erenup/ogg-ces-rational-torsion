"""Two-prime root-lift generator and exact 2,3-primary multipliers."""

from collections import defaultdict
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
SF = run_path(str(HERE / 'principal.py'))
need, generate = SF['need'], SF['generate']


def subgroup(labels):
    labels = list(labels)
    result = {(0, 0)}
    for weight, bits in labels:
        prior = tuple(result)
        current, signs = weight, bits
        while (current, signs) not in result:
            result.update(((value+current) % 12, word ^ signs) for value, word in prior)
            current, signs = (current+weight) % 12, signs ^ bits
    return result


def graded(level, group, primes, signed):
    stabilizers = [value for value in group if any(value % prime == 1 or
                   (signed and value % prime == prime-1) for prime in primes)]
    kernel = generate(level, stabilizers)
    order = len(group)//len(kernel)
    if not signed:
        return order
    leader = next(value for value in group if len(generate(level, (*kernel, value))) == len(group))
    char = {unit * pow(leader, exponent, level) % level: exponent for unit in kernel for exponent in range(order)}
    need(len(char) == len(group), 'incorrect cyclic quotient')
    grades = []
    for prime in primes:
        table = {}
        for index in range(1, prime):
            if index not in table:
                for unit, exponent in char.items():
                    key = unit * index % prime
                    need(table.setdefault(key, exponent) == exponent, 'character fails to descend to local orbit')
        need(all(table[number] == table[-number % prime] for number in table), 'unsigned grade')
        grades.append(table)
    return order, grades


def grade(pair, prime, table):
    horizontal, vertical = pair[0] % prime, pair[1] % prime
    if horizontal:
        return table[horizontal]
    return -table[vertical] if vertical else None


def allowed_labels(level, group, generators):
    quadratic = [value for value in group if (value**2+1) % level == 0]
    cubic = any((value**2+value+1) % level == 0 for value in group)
    labels = set()
    for bits in range(1 << len(generators)):
        character = {1: 0}
        pending = [1]
        consistent = True
        while pending:
            value = pending.pop()
            for index, gen in enumerate(generators):
                other = value*gen % level
                sign = character[value] ^ ((bits >> index) & 1)
                if other not in character:
                    character[other] = sign
                    pending.append(other)
                elif character[other] != sign:
                    consistent = False
        need(len(character) == len(group), 'character walk missed a group element')
        if consistent:
            for weight in range(12):
                if weight % 2 != character[level-1] or (cubic and weight % 3):
                    continue
                if quadratic and (weight % 2 or any(character[value] != (weight//2) % 2 for value in quadratic)):
                    continue
                labels.add((weight, bits))
    need(subgroup(labels) == labels, 'eligible labels do not form a group')
    return labels


def certify_exclusion(eligible, rational, signed, folded_order, unfolded_order):
    need(rational <= eligible and signed == rational, 'unaccounted signed relation character')
    index, rem = divmod(unfolded_order, folded_order)
    need(index and not rem, 'nonintegral even-lift index')
    cosets = {tuple(sorted(((weight+shift) % 12, bits ^ signs) for shift, signs in rational))
              for weight, bits in eligible}
    need(len(cosets)*len(rational) == len(eligible), 'incomplete label quotient')
    need(gcd(index, len(cosets)) == 1, 'unfolded classes could contain an untested primary relation')
    return len(cosets)-1


def row(level, generators, mutate=False):
    primes = SF['prime_divisors'](level)
    need(len(primes) == 2 and primes[0]*primes[1] == level and gcd(level, 6) == 1, 'requires good squarefree pair')
    group = generate(level, (-1, *generators))
    order, tables = graded(level, group, primes, True)
    whole = graded(level, group, primes, False)
    gens = [-1, *generators]
    orbits = {}
    atoms = defaultdict(lambda: [0, 0])
    lift_weight, lift_char, mass = 0, 0, 0
    for horizontal in range(level//2+1):
        common = gcd(horizontal, level)
        length = level//common
        for vertical in range(common) if horizontal else range(1, level//2+1):
            key = (horizontal, vertical)
            if key not in orbits:
                orbit = {(horizontal*unit % level, vertical*pow(unit, -1, level) % common) for unit in group}
                name = min(orbit)
                for item in orbit:
                    need(orbits.setdefault(item, name) == name, 'overlapping compressed orbit')
            name = orbits[key]
            vals = [grade(key, prime, table) for prime, table in zip(primes, tables)]
            vals = [None if val is None else val % order for val in vals]
            if vals[0] is not None and vals[1] is not None:
                entry = (vals[1]-vals[0])//order
            else:
                index = int(vals[0] is None)
                other = primes[1-index]
                prime = primes[index]
                inverse = pow(other, -1, prime)
                shifted = (horizontal*inverse, vertical*inverse)
                after = grade(shifted, prime, tables[index]) % order
                entry = ((1-2*index)*(after-vals[index]))//order
            bits = 0
            for index, unit in enumerate(gens):
                delta = ((horizontal*unit % level)-horizontal if horizontal else
                         (vertical*pow(unit, -1, level) % level)-vertical)
                bits |= (delta % 2) << index
            if mutate:
                bits &= ~1
            need(bits & 1, 'minus identity must reverse every signed index')
            atoms[name][0] = (atoms[name][0]+length) % 12
            if length % 2:
                atoms[name][1] ^= bits
            lift_weight += length*entry
            if (length*entry) % 2:
                lift_char ^= bits
            mass += length
    need(mass == (level**2-1)//2, 'missing signed coordinate')
    orbit_chars = subgroup(atoms.values())
    char = (lift_weight % 12, lift_char)
    chars = subgroup([*atoms.values(), char])
    image_index, rem = divmod(len(chars), len(orbit_chars))
    kernel, rem2 = divmod(order, image_index)
    need(not rem and not rem2 and all(weight % 2 == (bits & 1) for weight, bits in chars), 'invalid multiplier quotient')
    rational = []
    for prime in primes:
        size = len({min(unit % prime, -unit % prime) for unit in group})
        bits = 0
        for index, unit in enumerate(gens):
            sign = pow(unit, size, prime)
            need(sign in (1, prime-1), 'not a local sign')
            bits |= int(sign == prime-1) << index
        rational.append((size % 12, bits))
    rational_chars = subgroup(rational)
    need(rational_chars <= orbit_chars, 'rational relation missing on geometric side')
    excluded = certify_exclusion(allowed_labels(level, group, gens), rational_chars, chars, order, whole)
    return (order, whole, char, len(orbit_chars), len(chars), kernel, chars == rational_chars,
            excluded, ','.join(f'{weight}:{bits}' for weight, bits in sorted(chars)))


def direct_control():
    level, primes = 85, (5, 17)
    order, tables = graded(level, generate(level, (-1, 3)), primes, True)
    def residues(pair):
        return [None if (raw := grade(pair, prime, table)) is None else raw % order
                for prime, table in zip(primes, tables)]
    def numerator(pair, val):
        if None not in val:
            return val[1] - val[0]
        index = int(val[0] is None)
        inverse = pow(primes[1-index], -1, primes[index])
        return (1-2*index)*(residues((pair[0]*inverse, pair[1]*inverse))[index] - val[index])
    total = 0
    for unit, translation in ((1, 1), (3, 3), (-1, 0)):
        inverse = pow(unit, -1, level)
        change = lambda pair: ((unit*pair[0]) % level, (translation*pair[0]+inverse*pair[1]) % level)
        increment = (residues(change((1, 0)))[0] - residues((1, 0))[0]) % order
        local_carries = []
        for prime, table in zip(primes, tables):
            carries = {}
            for first in range(prime):
                for second in range(prime):
                    if not first and not second:
                        continue
                    start = (first, second)
                    diff = grade(change(start), prime, table) % order - grade(start, prime, table) % order - increment
                    quotient, rem = divmod(diff, order)
                    need(not rem, 'nonintegral local carry')
                    carries[start] = quotient
            local_carries.append(carries)
        for first in range(level):
            for second in range(level):
                if not first and not second:
                    continue
                pair = first, second
                target = change(pair)
                start_val, end_val = residues(pair), residues(target)
                start_div, end_div = numerator(pair, start_val), numerator(target, end_val)
                local = [(first % prime, second % prime) for prime in primes]
                if None not in start_val:
                    change_by_rel = local_carries[1][local[1]] - local_carries[0][local[0]]
                else:
                    index = int(start_val[0] is None)
                    prime = primes[index]
                    scalar = pow(primes[1-index], -1, prime)
                    shifted = tuple(number*scalar % prime for number in local[index])
                    change_by_rel = (1-2*index)*(local_carries[index][shifted]-local_carries[index][local[index]])
                need(end_div//order - start_div//order == change_by_rel and
                     end_div-start_div == order*change_by_rel, 'floor lift fails integral relation identity')
                parity_x, parity_y = first % 2, second % 2
                base = level**2 + 2*second*(first-level) if first else 0
                translate = 2*((parity_x*parity_y+parity_x+parity_y)*level**2-level*(parity_x*second-parity_y*first))
                phase = 1+2*first if first else 2*second
                need((phase-base-translate) % 4 == 0, 'phase differs from direct product and translation law')
                total += 1
    print('full signed-lift relation and Fourier phase checked on unsigned slots/generators:', total)


def main():
    print('N\tgens\tsigned_lift\tunfolded_lift\tcarry_label\t|orbit_chars|\t|all_signed_chars|\tunit_kernel\tgeometric_signed=rational\tnonzero_excess_classes_excluded\t(weight:signbits)')
    for level, gens in ((85, (2,)), (85, (3,)), (133, (4,)), (697, (3,)), (949, (33,)), (7081, (44,))):
        result = row(level, gens)
        print(level, ','.join(map(str, gens)), *result, sep='\t')
    direct_control()
    try:
        row(85, (2,), mutate=True)
    except (ArithmeticError, ValueError, RuntimeError):
        print('planted loss of signed orientation: rejected')
    else:
        raise ArithmeticError('accepted orientation mutation')
    try:
        certify_exclusion({(0, 0), (6, 0)}, {(0, 0)}, {(0, 0)}, 2, 4)
    except ValueError as error:
        need(str(error) == 'unfolded classes could contain an untested primary relation', 'wrong rejection')
        print('planted missing even lift at the claimed prime: rejected')
    else:
        raise ArithmeticError('accepted an unresolved even-lift index')


if __name__ == '__main__':
    main()
