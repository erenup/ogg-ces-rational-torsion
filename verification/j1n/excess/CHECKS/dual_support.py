"""Local normal forms, orbit-column saturation and its actual cubic weight."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import gcd, prod
from pathlib import Path
from runpy import run_path


SF = run_path(str(Path(__file__).with_name('principal.py')))
need = SF['need']
CASES = (((7, 19, 37), ((2, 4, 1), (1, 1, 10))),
         ((7, 19, 109), ((2, 4, 3),)),
         ((7, 13, 31, 43), ((2, 1, 5, 6), (1, 3, 5, 36))),
         ((19, 151, 1483), ((4, 32, 38),)))


def depth(number):
    need(number > 0, 'nonpositive 3-order')
    exponent = 0
    while number % 3 == 0:
        exponent += 1
        number //= 3
    need(number == 1, 'claimed 3-power has another prime factor')
    return exponent


def local_info(prime):
    factors = SF['prime_divisors'](prime - 1)
    primitive = next(base for base in range(2, prime) if all(pow(base, (prime - 1) // divisor, prime) != 1 for divisor in factors))
    logs = {pow(primitive, exponent, prime): exponent for exponent in range(prime - 1)}
    need(set(logs) == set(range(1, prime)), 'field or primitive root failed')
    unit = prime - 1
    while unit % 3 == 0:
        unit //= 3
    return primitive, (prime - 1) // unit, unit, logs


def replace(values, pos, value):
    return values[:pos] + (value,) + values[pos + 1:]


def translate(slot, size, shift):
    if not slot:
        return 0
    side, index = divmod(slot - 1, size)
    return 1 + side * size + (index + shift) % size


def add_scaled(out, inputs, scale, mod):
    for pos, value in inputs:
        updated = (out.get(pos, 0) + scale * value) % mod
        if updated:
            out[pos] = updated
        else:
            out.pop(pos, None)


def layers(rows, cols, size_s, weight, expected_rank):
    exponent = depth(size_s)
    def log_order(data, power):
        return depth(SF['LocalSpan'](3, 3**power, cols).order(data))
    logs = [0] + [log_order(rows, power) for power in range(1, exponent + 2)]
    differences = [right - left for left, right in zip(logs, logs[1:])]
    need(differences[-1] == expected_rank and sorted(differences) == differences, 'unsaturated orbit rank')
    defect = [3**index for index in range(1, exponent + 1) for _ in range(differences[index] - differences[index - 1])]
    augmented = [[3 * value for value in row] for row in rows] + [weight]
    extra = log_order(augmented, exponent + 1) - logs[exponent]
    need(extra in (0, 1), 'impossible saturated weight image')
    return logs, defect, 3**extra


def span_witness(rows, target, modulus):
    width = len(target)
    work = {}
    for index, row in enumerate(rows):
        key = tuple(value % modulus for value in row)
        if any(key):
            work.setdefault(key, {index: 1})
    left, used = list(target), {}
    for pos in range(width):
        divisor, pivot = min(((gcd(row[pos], modulus), row) for row in work if row[pos]), default=(modulus, None))
        if left[pos] % divisor:
            return None
        if pivot is None:
            continue
        coordinates = work.pop(pivot)
        inverse = pow(pivot[pos] // divisor, -1, modulus)
        base = tuple(inverse * value % modulus for value in pivot)
        coordinates = {index: value * inverse % modulus for index, value in coordinates.items()}
        scale = left[pos] // divisor
        left = [(value - scale * entry) % modulus for value, entry in zip(left, base)]
        add_scaled(used, coordinates.items(), scale, modulus)
        following = {}
        for row, original in work.items():
            scale = row[pos] // divisor
            next_row = tuple((value - scale * entry) % modulus for value, entry in zip(row, base)) if scale else row
            if any(next_row) and next_row not in following:
                values = dict(original)
                add_scaled(values, coordinates.items(), -scale, modulus)
                following[next_row] = values
        scale = modulus // divisor
        wrap = tuple(scale * value % modulus for value in base)
        if any(wrap):
            following.setdefault(wrap, {index: value * scale % modulus for index, value in coordinates.items()})
        work = following
    need(not any(left) and all(sum(value * rows[index][col] for index, value in used.items()) % modulus == target[col]
         for col in range(width)), 'dual witness does not multiply back')
    return used


def row(primes, supplied, mutation=False):
    local = [local_info(prime) for prime in primes]
    sizes = tuple(data[1] for data in local)
    arity = len(primes)
    zero = (0,) * arity
    steps = [tuple(data[3][value] % size for data, size, value in zip(local, sizes, generator, strict=True)) for generator in supplied]
    sylow, queue = {zero}, [zero]
    for element in queue:
        for step in steps:
            image = tuple((value + change) % size for value, change, size in zip(element, step, sizes))
            if image not in sylow:
                sylow.add(image)
                queue.append(image)
    need(all(any(element[pos] for element in sylow) for pos in range(arity)) and
         not any(all(value and 3 * value % size == 0 for value, size in zip(element, sizes)) for element in sylow),
         'cubic-excess hypotheses absent')
    precision = 3 * len(sylow)
    all_keys = list(product(*(range(2 * size + 1) for size in sizes)))[1:]
    normal = {key: index for index, key in enumerate(key for key in all_keys if all(slot != 2 * size for slot, size in zip(key, sizes)))}
    need(len(normal) == prod(2 * size for size in sizes) - 1, 'normal-form rank')

    def frobenius(key, omitted, plant=False):
        shifted = []
        for pos, (slot, data, prime, size) in enumerate(zip(key, local, primes, sizes)):
            if pos == omitted or not slot:
                shifted.append(slot)
                continue
            offset = data[3][primes[omitted] % prime]
            shifted.append(translate(slot, size, -offset if plant and slot > size else offset))
        return tuple(shifted)

    @lru_cache(None)
    def reduce_slot(key):
        if key == zero:
            return ()
        if key in normal:
            return ((normal[key], 1),)
        pos = next(index for index, (slot, size) in enumerate(zip(key, sizes)) if slot == 2 * size)
        shorter = replace(key, pos, 0)
        size = sizes[pos]
        inverse = pow(local[pos][2], -1, precision)
        reduced = {}
        add_scaled(reduced, reduce_slot(frobenius(shorter, pos, mutation)), inverse, precision)
        add_scaled(reduced, reduce_slot(shorter), -inverse, precision)
        for slot in range(1, 2 * size):
            add_scaled(reduced, reduce_slot(replace(key, pos, slot)), -primes[pos] if slot <= size else -1, precision)
        return tuple(sorted(reduced.items()))

    checked = 0
    for key in [zero] + all_keys:
        for pos, (slot, size) in enumerate(zip(key, sizes)):
            if slot:
                continue
            expression = {}
            for source in range(1, 2 * size + 1):
                multiplicity = local[pos][2] * (primes[pos] if source <= size else 1)
                add_scaled(expression, reduce_slot(replace(key, pos, source)), multiplicity, precision)
            image = []
            for other, (state, data, prime, length) in enumerate(zip(key, local, primes, sizes)):
                if not state:
                    image.append(0)
                    continue
                side, index = divmod(state - 1, length)
                actual = pow(data[0], index, prime) * primes[pos] % prime
                image.append(1 + side * length + data[3][actual] % length)
            add_scaled(expression, reduce_slot(tuple(image)), -1, precision)
            add_scaled(expression, reduce_slot(key), 1, precision)
            need(not expression, 'residue multiplication disagrees with a support relation')
            checked += 1
    columns, unseen = [], set(all_keys)
    for key in all_keys:
        if key not in unseen:
            continue
        orbit = {tuple(translate(slot, size, value if slot <= size else -value)
                       for slot, size, value in zip(key, sizes, element)) for element in sylow}
        need(orbit <= unseen and len(orbit) % 3 == 0, 'bad diagonal orbit or weight')
        unseen -= orbit
        column = {}
        for element in orbit:
            add_scaled(column, reduce_slot(element), 1, precision)
        need(sum(column.values()) % 3 == 0, 'relation changed orbit augmentation mod 3')
        columns.append(column)
    need(not unseen, 'missing source orbit')
    dense = [[0] * len(columns) for _ in normal]
    for index, column in enumerate(columns):
        for pos, value in column.items():
            dense[pos][index] = value
    weight = [sum(column.values()) % precision for column in columns]
    rank, remainder = divmod(len(normal) + 1, len(sylow))
    need(not remainder, 'nonintegral fixed-trace rank')
    logs, defect, image = layers(dense, len(columns), len(sylow), weight, rank - 1)
    need(all(value % 3 == 0 for value in weight), 'orbital weight is not divisible by three')
    witness = span_witness(dense, [value // 3 for value in weight], len(sylow))
    need((witness is not None) == (image == 1), 'direct weight certificate disagrees with Smith image')
    if prod(primes) == 4921 and witness is not None:
        print('DUAL 4921 modulus', len(sylow), 'nonzero (normal-row-index,coefficient)', sorted(witness.items()), flush=True)
    print('N', prod(primes), 'primes', primes, 'roots', tuple(data[0] for data in local), 't', sizes,
          '|S|', len(sylow), 'precision', precision, 'relations', checked, 'M-rank', len(all_keys),
          'L-rank', len(normal), 'orbits', len(columns), 'fixed-rank', rank - 1, 'image-logs', logs,
          'lift-quotient', defect, '|I3|', image, flush=True)
    reduce_slot.cache_clear()
    return defect, image


def controls():
    logs, defect, image = layers([[3]], 1, 3, [3], 1)
    need((logs, defect, image) == ([0, 0, 1], [3], 3), 'missed positive weight in a saturation')
    print('PLANTED 3Z in Z: all generating weights vanish, saturated image is F3')
    logs, defect, image = layers([[9, 0], [0, 3]], 2, 9, [0, 0], 2)
    need(defect == [3, 9] and image == 1, 'missed mixed saturated quotient with zero weight')
    print('PLANTED lift quotient C3 x C9 with zero weight')
    need(span_witness([[3]], [1], 3) is None and span_witness([[3]], [3], 9) == {0: 1}, 'invalid dual divisibility test')
    print('REJECT false dual membership; verify a nonunit pivot witness by multiplication')
    try:
        row(*CASES[0], mutation=True)
    except ValueError as error:
        need(str(error) == 'residue multiplication disagrees with a support relation', 'unexpected mutation refusal')
        print('REJECT using the inverse cross-prime scalar on minus slots')
    else:
        raise ValueError('accepted wrong cross-prime scalar')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--level', type=int)
    parser.add_argument('--controls', action='store_true')
    arguments = parser.parse_args()
    if arguments.controls:
        controls()
    else:
        selection = [entry for entry in CASES if not arguments.level or prod(entry[0]) == arguments.level]
        need(bool(selection), 'unknown cubic support key')
        expected = (([3] * 3, 1), ([3] * 3 + [9], 1), ([3] * 15, 1), ([3] * 3, 1))
        for entry in selection:
            result = row(*entry)
            need(result == expected[CASES.index(entry)], 'printed cubic statement is not reproduced')
