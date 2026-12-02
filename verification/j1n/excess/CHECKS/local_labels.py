from functools import lru_cache
from math import gcd, prod
from itertools import product


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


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


