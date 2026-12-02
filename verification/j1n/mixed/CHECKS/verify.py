"""Check the constructive moment and sign witnesses against full signed diamond descent."""

import argparse
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
for name, digest in (
    ('jh_integer.py', '86baba111ac03f9f20398ab8a4d30f0283b1b9cf3541aab9bdd74e26b700c828'),
    ('signed_presentation.py', '225047b0a624d4ae007450feeca1e1abbc0f276546fa06ab475876f2e3fdaeb2'),
):
    if sha256((HERE / name).read_bytes()).hexdigest() != digest:
        raise ValueError('changed signed-presentation source: ' + name)
FULL = run_path(str(HERE / 'signed_presentation.py'))
fold, need = FULL['signed'], FULL['need']


def primes(value):
    candidate = 2
    while candidate * candidate <= value:
        if value % candidate == 0:
            yield candidate
            while value % candidate == 0:
                value //= candidate
        candidate += 1
    if value > 1:
        yield value


def valuation(value, prime):
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent


def permutation_bit(labels, unit, level):
    pending = set(labels)
    cycles = 0
    while pending:
        start = min(pending)
        current = start
        while current in pending:
            pending.remove(current)
            current = fold(unit * current, level)
        need(current == start, 'list is not a union of orbits')
        cycles += 1
    return (len(labels) - cycles) % 2


def orbit_quotient(mark, level):
    need(mark >= 1 and level >= 4 and level % mark == 0, 'invalid mark for the orbit quotient')
    modulus = level * gcd(level, 2)
    deck = {fold(unit, level) for unit in range(1, level) if gcd(unit, level) == 1
            and unit % mark in (1 % mark, -1 % mark)}
    step = modulus // gcd(modulus, *(unit**2-1 for unit in deck))
    labels = set(range(1, level//2+1))
    full_rows = [[12, 0], [0, modulus], *([1, label**2] for label in labels)]
    need(FULL['index_of'](FULL['hermite'](full_rows, 2, 12*modulus)) == 1, 'moments not onto')
    fixed_order = modulus // step
    rows = [[12, 0], [0, fixed_order]]
    while labels:
        start = min(labels)
        orbit = {fold(unit*start, level) for unit in deck}
        need(start in orbit and orbit <= labels, 'invalid global orbit partition')
        labels.difference_update(orbit)
        square = sum(label**2 for label in orbit)
        need(square % step == 0, 'orbit square not fixed')
        rows.append([len(orbit), square//step])
    return step, tuple(FULL['smith'](FULL['hermite'](rows, 2, 12*fixed_order)))


def check(mark, level, mutation=''):
    need(level >= mark >= 4 and level % mark == 0, 'not a mixed marking')
    group = tuple(unit for unit in range(1, level) if gcd(unit, level) == 1 and unit % mark == 1)
    folded = tuple(sorted(fold(unit, level) for unit in group))
    need(len(folded) == len(set(folded)), 'not unique marked representatives')
    need(all((unit**2 - trace*unit + 1) % level for unit in group for trace in (-1, 0, 1)),
         'elliptic trace occurs in the mixed subgroup')
    fixed = level // mark
    need(all(fold(unit * fixed, level) == fixed for unit in group), 'mark not fixed')
    need(fold(fixed * 2, level) not in (0, fixed), 'x-normalization has a pole')
    global_mod = level * gcd(2, level)
    global_step = global_mod // gcd(global_mod, *(unit**2-1 for unit in group))
    deltas = [global_mod]
    sign_rows = []

    def eigenunit(labels, expected, mismatch='wrong Vandermonde character'):
        labels = [fold(label, level) for label in labels]
        need(0 not in labels and len(labels) == len(set(labels)), 'collision of Vandermonde labels up to sign')
        row = tuple(permutation_bit(labels, unit, level) for unit in group)
        need(row == tuple(expected(unit) for unit in group), mismatch)
        sign_rows.append(row)

    for prime in primes(level):
        depth, marked = valuation(level, prime), valuation(mark, prime)
        local = prime**depth
        modulus = local * (2 if prime == 2 and mutation != 'halve-even' else 1)
        step = modulus // gcd(modulus, *(unit**2-1 for unit in group))
        if depth == marked:
            orbit = [fold((3 if prime == 3 else 2) * fixed, level)]
        elif marked == 0 and prime >= 5:
            orbit = []
        else:
            orbit = sorted({fold(unit * (level // local), level) for unit in group})
            if prime == 2 and marked <= 1:
                base, count = 5, 2**max(depth-2, 0)
            elif prime == 3 and marked == 0:
                base, count = 4, 3**(depth-1)
            else:
                base, count = 1+prime**marked, prime**(depth-marked)
            explicit = {fold((level // local) * pow(base, idx, local), level) for idx in range(count)}
            need(len(orbit) == count and set(orbit) == explicit, 'local power list is not the global signed orbit')
            if mutation == 'unfold-square' and prime == 2:
                orbit += orbit[:]
        need(0 not in orbit, 'zero orbit label')
        delta = sum(label**2 - fixed**2 for label in orbit)
        need(gcd(modulus, delta) == step, 'chosen orbit misses the local fixed square moment')
        deltas.append(delta)
        if prime != 2 and marked == 0:
            anchor = 0 if mutation in ('unanchor', 'folded-unanchor') else fixed
            labels = [anchor + idx*(level//prime) for idx in range(1, prime)]
            mismatch = 'wrong Vandermonde character'
            if mutation == 'folded-unanchor':
                labels = sorted({fold(label, level) for label in labels})
                mismatch = 'distinct unanchored orbit gives the wrong quadratic character'
            eigenunit(labels, lambda unit: int(pow(unit, (prime-1)//2, prime) != 1), mismatch)
        elif prime == 2 and depth > marked >= 2:
            point = level // 2**(marked+1)
            eigenunit([point, (1+2**marked) * point], lambda unit: (unit-1)//2**marked % 2)
        elif prime == 2 and marked <= 1 and depth >= 2:
            anchor = 2**marked * fixed
            eigenunit([anchor + level//4, anchor - level//4], lambda unit: (unit-1)//2 % 2)
            if depth >= 3 and mutation != 'skip-eight':
                eigenunit([level//8, 3*(level//8)], lambda unit: int(unit % 8 not in (1, 7)))
    need(gcd(*deltas) == global_step, 'global weight-zero square residues incomplete')
    images = {unit: tuple(row[idx] for row in sign_rows) for idx, unit in enumerate(group)}
    squares = {unit * unit % level for unit in group}
    need({unit for unit, bits in images.items() if not any(bits)} == squares
         and len(set(images.values())) == 2**len(sign_rows), 'unit signs do not separate the deck group modulo squares')
    cohomology, excess = FULL['presentation'](level, folded)[:2]
    need(cohomology == excess == (), 'full signed presentation disagrees')
    need(orbit_quotient(mark, level) == (global_step, ()), 'all-orbit fixed moment quotient disagrees')
    return len(group), global_step, len(sign_rows)


CONTROLS = (
    (4, 8, 'halve-even', 'chosen orbit misses the local fixed square moment'),
    (5, 40, 'unfold-square', 'chosen orbit misses the local fixed square moment'),
    (4, 28, 'unanchor', 'collision of Vandermonde labels up to sign'),
    (4, 28, 'folded-unanchor', 'distinct unanchored orbit gives the wrong quadratic character'),
    (5, 40, 'skip-eight', 'unit signs do not separate the deck group modulo squares'),
)


def report_pair(mark, level, result):
    order, step, rank = result
    print(f'B={mark} L={level} |G|={order} fixed_square_step={step} quadratic_rank={rank}')


def verify_all():
    pairs = [(mark, level) for level in range(4, 201) for mark in range(4, level+1) if level % mark == 0]
    extra = ((4, 256), (5, 2560), (6, 432), (8, 768), (9, 648), (12, 360), (15, 675), (27, 216), (48, 288))
    need(len(pairs) == 732 and len(set(pairs + list(extra))) == 741, 'incomplete mixed domain')
    ranks = Counter()
    for mark, level in pairs + list(extra):
        result = check(mark, level)
        ranks[result[2]] += 1
        if (mark, level) in extra:
            report_pair(mark, level, result)
    print(f'all {len(pairs)} mixed pairs through L=200 plus {len(extra)} higher pairs: moments, actual signs, '
          f'full signed H1 and inertia agree; sign ranks={sorted(ranks.items())}')
    print('All global orbit sums give zero fixed moment quotient at the same 741 pairs.')
    for mark, level, expected in ((1, 5, (2,)), (1, 7, (3,)), (3, 21, (3,)), (1, 12, ())):
        factors = orbit_quotient(mark, level)[1]
        need(factors == expected, 'small-mark fixed moment contrast changed')
        print(f'all-orbit contrast B={mark} L={level}: fixed moment quotient {factors}')
    cycle = (4, 8, 12)
    need(tuple(fold(5*label, 28) for label in cycle) == cycle[1:]+cycle[:1]
         and permutation_bit(cycle, 5, 28) == 0 and pow(5, 3, 7) == 6, 'wrong substantive anchor witness')
    print('B=4 L=28: multiplier 5 cycles (4,8,12), sign +1 instead of the required -1.')
    for mark, level, mutation, message in CONTROLS:
        try:
            check(mark, level, mutation)
        except ValueError as error:
            need(str(error) == message, 'wrong negative-control failure: ' + str(error))
        else:
            raise ValueError('negative control did not fail: ' + mutation)
        print(f'REJECT B={mark} L={level} {mutation}: {message}')
    nonmixed = FULL['generated'](85, (2,))
    need(FULL['presentation'](85, nonmixed)[1] == (2,), 'nonmixed contrast lost its excess')
    print('nonmixed contrast N=85 H=<-1,2>: excess [2]')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--pair', nargs=2, type=int, metavar=('B', 'L'))
    action.add_argument('--orbit-pair', nargs=2, type=int, metavar=('B', 'L'))
    parser.add_argument('--mutate', choices=tuple(control[2] for control in CONTROLS))
    options = parser.parse_args()
    if options.mutate:
        need(options.pair is not None and any((*options.pair, options.mutate) == control[:3] for control in CONTROLS),
             'select the indicated control pair')
    if options.orbit_pair:
        mark, level = options.orbit_pair
        step, factors = orbit_quotient(mark, level)
        print(f'B={mark} L={level} fixed_square_step={step} fixed moment quotient {factors}')
    elif options.pair:
        report_pair(*options.pair, check(*options.pair, mutation=options.mutate))
    else:
        verify_all()
