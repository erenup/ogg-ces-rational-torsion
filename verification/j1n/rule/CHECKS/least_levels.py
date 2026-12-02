"""First occurrences from all primary subgroups of the ambient rational diamond group."""

import argparse
from functools import lru_cache
from math import gcd, prod


CERTIFIED_LEVELS = {
    (1, 0, 0): 80, (0, 0, 1): 133, (0, 1, 0): 697,
    (1, 0, 1): 949, (2, 0, 0): 1040, (0, 1, 1): 7081,
}
STATED_GENERATORS = {
    (1, 0, 0): (3, 13), (0, 0, 1): (4,), (0, 1, 0): (3,),
    (1, 0, 1): (33,), (2, 0, 0): (83, 187, 203), (0, 1, 1): (44,),
}


def generated(level, generators):
    group, frontier = {1 % level}, [1 % level]
    while frontier:
        value = frontier.pop()
        for generator in (level - 1, *generators):
            image = value * generator % level
            if image not in group:
                group.add(image)
                frontier.append(image)
    return frozenset(group)


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(None)
def factors(number):
    parts = []
    candidate = 2
    while candidate*candidate <= number:
        depth = 0
        while number % candidate == 0:
            depth += 1
            number //= candidate
        if depth:
            parts.append((candidate, depth))
        candidate += 1
    if number > 1:
        parts.append((number, 1))
    return tuple(parts)


def primary_subgroups(level, prime, ambient):
    initial = frozenset((1, level-1)) if prime == 2 else frozenset((1,))
    seed = (level-1,) if prime == 2 else ()
    seen = {initial}
    queue = [(initial, seed)]
    powers = {value: pow(value, prime, level) for value in ambient}
    for group, generators in queue:
        yield group, generators
        used = set(group)
        for value, power in powers.items():
            if value in used or power not in group:
                continue
            enlarged = frozenset(old * pow(value, step, level) % level for step in range(prime) for old in group)
            require(len(enlarged) == prime*len(group), 'incorrect primary index')
            used.update(enlarged)
            if enlarged not in seen:
                seen.add(enlarged)
                queue.append((enlarged, (*generators, value)))


def primary_ambient(level, units, prime):
    size = len(units)
    power = 1
    while size % prime == 0:
        size //= prime
        power *= prime
    result = [unit for unit in units if pow(unit, power, level) == 1]
    require(len(result) == power, 'wrong ambient Sylow subgroup')
    return result


def binary(level, group, generators):
    squares = {unit*unit % level for unit in group}
    involutions = {unit for unit in group if unit*unit % level == 1}
    odd_weight = level-1 not in squares
    numerator = 2*len(involutions) if odd_weight else len(involutions.intersection(squares))
    divisors = [prime for prime, _ in factors(level) if prime % 2]
    divisors.extend(2**digit for digit in range(1, dict(factors(level)).get(2, 0)))
    relations = {(0, 0)}
    for divisor in divisors:
        size = len({min(unit % divisor, -unit % divisor) for unit in group})
        word = 0
        for index, unit in enumerate(generators):
            if divisor % 2:
                residue = pow(unit, size, divisor)
                require(residue in (1, divisor-1), 'bad odd norm')
                sign = residue != 1
            elif divisor == 2:
                sign = unit % 4 == 3
            else:
                residue = pow(unit, size, 2*divisor)
                require(residue in (1, divisor-1, divisor+1, 2*divisor-1), 'bad binary norm')
                sign = residue in (divisor+1, 2*divisor-1)
            word |= int(sign) << index
        relations = {((weight+step*size) % 4, char ^ (word if step % 2 else 0))
                     for weight, char in relations for step in range(4)}
    order, remainder = divmod(numerator, len(relations))
    require(not remainder and order > 0 and order & (order-1) == 0, 'invalid primary index')
    quartic = int(odd_weight and (2, 0) not in relations)
    twos = order.bit_length()-1-2*quartic
    require(twos >= 0, 'invalid quartic factor')
    return twos, quartic


def cubic_witness(level, units):
    odd_primes = [prime for prime, _ in factors(level) if prime != 3]
    if level % 2 == 0 or level % 9 == 0 or any(prime % 3 != 1 for prime in odd_primes):
        return None
    ambient = primary_ambient(level, units, 3)
    for group, generators in primary_subgroups(level, 3, ambient):
        if all(any(unit % prime != 1 for unit in generators) for prime in odd_primes) and not any(
                (unit*unit+unit+1) % level == 0 for unit in group):
            return generators
    return None


def viable(level, target):
    _, quartic, cubic = target
    primes = [prime for prime, _ in factors(level) if prime != 2]
    if cubic and (level % 2 == 0 or level % 9 == 0 or any(prime != 3 and prime % 3 != 1 for prime in primes)):
        return False
    return not quartic or (level % 4 != 0 and all(prime % 4 == 1 for prime in primes) and
                           sum(prime % 8 == 1 for prime in primes) >= 2)


def types_at(level, allow_cubic=True):
    if level <= 5:
        return {(0, 0, 0): ()}, 0
    units = [value for value in range(1, level) if gcd(value, level) == 1]
    thirds = cubic_witness(level, units) if allow_cubic else None
    candidates = [(0, ())] if thirds is None else [(0, ()), (1, thirds)]
    found = {}
    count = 0
    for group, generators in primary_subgroups(level, 2, primary_ambient(level, units, 2)):
        count += 1
        pair = binary(level, group, generators)
        for third, third_gens in candidates:
            found.setdefault((*pair, third), (*generators[1:], *third_gens))
    return found, count


def first_levels(targets, limit):
    targets = set(targets)
    found = {(0, 0, 0): (1, ())} if (0, 0, 0) in targets else {}
    subgroup_count = 0
    last = 1
    for level in range(6, limit+1):
        if len(found) == len(targets):
            break
        last = level
        if not any(viable(level, target) for target in targets-found.keys()):
            continue
        types, count = types_at(level, any(target[2] for target in targets-found.keys()))
        subgroup_count += count
        for target, generators in types.items():
            if target in targets and target not in found:
                found[target] = (level, generators)
    return found, last, subgroup_count


def first_primes(count, modulus):
    result = []
    candidate = modulus+1
    while len(result) < count:
        if factors(candidate) == ((candidate, 1),):
            result.append(candidate)
        candidate += modulus
    return result


def upper_bound(twos, quartic, cubic):
    require(twos >= 0 and quartic in (0, 1) and cubic in (0, 1), 'invalid group type')
    if (twos, quartic) == (0, 0):
        return 133 if cubic else 1
    if quartic:
        return prod(first_primes(twos+2, 144 if cubic else 16))
    return 3*prod(first_primes(twos+1, 36 if cubic else 4))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--type', type=int, nargs=3, metavar=('TWOS', 'FOURS', 'THREES'))
    parser.add_argument('--through', type=int)
    parser.add_argument('--bound-only', action='store_true')
    options = parser.parse_args()
    require(options.through is None or options.through >= 1, 'positive search limit required')
    if options.type:
        target = tuple(options.type)
        bound = upper_bound(*target)
        if options.bound_only:
            print(f'type={target}: constructive upper bound {bound}')
        else:
            thru = bound if options.through is None else options.through
            found, _, _ = first_levels((target,), thru)
            require(target in found or thru < bound, 'constructive witness missing')
            print(f'type={target}: least level and generators {found[target]}' if target in found else f'type={target}: absent through {thru}')
    else:
        require(not options.bound_only, 'a bound requires a group type')
        limit = max(CERTIFIED_LEVELS.values()) if options.through is None else options.through
        data, last, count = first_levels(CERTIFIED_LEVELS, limit)
        if options.through is None:
            require(data.keys() == CERTIFIED_LEVELS.keys(), 'incomplete six-minimum certificate')
            require(all(data[kind][0] == level for kind, level in CERTIFIED_LEVELS.items()),
                    'incorrect least level in six-minimum certificate')
            require(all(generated(level, data[kind][1]) == generated(level, STATED_GENERATORS[kind])
                        for kind, level in CERTIFIED_LEVELS.items()),
                    'attaining subgroup differs from the stated one')
        else:
            print(f'Partial search through {limit}: absence is bounded.')
        print(f'N=1..{last}: {count} sign-containing subgroups of the binary Sylow groups evaluated')
        for kind in CERTIFIED_LEVELS:
            print(kind, data[kind] if kind in data else f'absent through {limit}')
