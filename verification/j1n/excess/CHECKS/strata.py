from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path


TESTS = run_path(str(Path(__file__).with_name('support_rows.py')))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def generated(moduli, generators):
    identity = (0,) * len(moduli)
    found, pending = {identity}, [identity]
    while pending:
        element = pending.pop()
        for generator in generators:
            target = tuple((left + right) % modulus for left, right, modulus in zip(element, generator, moduli, strict=True))
            if target not in found:
                found.add(target)
                pending.append(target)
    return found


def classify(primes, words):
    data = [TESTS['SUPPORT']['local'](prime) for prime in primes]
    slots = range(len(primes))
    live = Counter()
    total = Counter()
    for size in range(1, len(primes) + 1):
        for support in combinations(slots, size):
            lengths = tuple(data[slot][0] for slot in support)
            frobenii = [tuple(data[slot][2][primes[source] % primes[slot]] for slot in support) for source in slots if source not in support]
            scalars = generated(lengths, frobenii)
            for signs in product((1, -1), repeat=size):
                total[size] += 1
                projected = [tuple(sign * word[slot] % data[slot][0] for sign, slot in zip(signs, support, strict=True)) for word in words]
                if all(generator in scalars for generator in projected):
                    live[size] += 1
    return [live[size] for size in range(1, len(primes) + 1)], [total[size] for size in range(1, len(primes) + 1)]


def prime_test(value):
    return value >= 2 and all(value % divisor for divisor in range(2, isqrt(value) + 1))


def pair(left, right):
    return all(pow(prime, (modulus - 1) // 3, modulus) == 1 and pow(prime, (modulus - 1) // 9, modulus) != 1
               for prime, modulus in ((left, right), (right, left)))


def first_clique():
    primes = [value for value in range(19, 20001, 18) if value % 27 != 1 and prime_test(value)]
    def extend(selected, candidates):
        if len(selected) == 4:
            return selected
        for index, prime in enumerate(candidates):
            result = extend((*selected, prime), [other for other in candidates[index + 1:] if pair(prime, other)])
            if result is not None:
                return result
        return None
    return extend((), primes)


def run(mutation):
    for name, primes, words in TESTS['ROWS']:
        live, total = classify(primes, words)
        require(live[0] > 0 and live[-1] == 0, 'stratum detector accidentally decides a selected row')
        print(f'{name}: oriented strata not separated / total, in increasing support size: {live} / {total}.')
    primes = first_clique()
    require(primes == (73, 1801, 11251, 17569), 'selection rule gave another clique')
    words = ((1,0,1,1), (0,1,1,-1))
    if mutation == 'root':
        words = ((1,0,1,1), (0,1,1,1))
    subgroup = generated((9,)*4, words)
    require(len(subgroup) == 81 and all(len({point[slot] for point in subgroup}) == 9 for slot in range(4)), 'incorrect rational 3-Sylow')
    require(not any(all(value in (3,6) for value in point) for point in subgroup), 'elliptic cubic root in D')
    require(all(any(all(point[slot] in (3,6) for slot in range(4) if slot != removed) for point in subgroup) for removed in range(4)), 'D no longer deletion-minimal')
    lengths = [TESTS['SUPPORT']['local'](prime) for prime in primes]
    scalar_orders = [9 // gcd(9, lengths[target][2][primes[source] % primes[target]]) for source, target in permutations(range(4),2)]
    if mutation == 'scalar':
        scalar_orders[0] = 9
    require(scalar_orders == [3]*12, 'external scalar reaches the local projection or is trivial')
    live, total = classify(primes, words)
    require(live == [0]*4 and sum(total) == 80, 'unseparated class at D')
    print(f'D: n={prod(primes)}, primes={primes}, plane=(x,y,x+y,x-y) mod 9, |S|=81, exp=9. All 12 directed orders have 3-part exactly 3. No elliptic root; every deletion admits one.')
    print(f'D: {live} / {total}; all 80 oriented strata have zero invariant weight. I3=0 by the character test, not by computing L-invariants.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--mutate', choices=('root','scalar'))
    try:
        run(parser.parse_args().mutate)
    except (ValueError, KeyError, OSError) as error:
        raise SystemExit(f'REFUSED: {error}') from error
