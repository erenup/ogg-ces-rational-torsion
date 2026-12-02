"""The quadratic-character plane at 5*17*41, with its full cusp action."""

from argparse import ArgumentParser
from itertools import combinations
from math import gcd, prod
from pathlib import Path
from runpy import run_path


binary = run_path(str(Path(__file__).with_name('vertical.py')))
surface_lib = binary['SF']
require = binary['need']
primes = (5, 17, 41)
level = prod(primes)


def separator(matrix, residues, denominator):
    modulus = 4 * (denominator & -denominator)
    width = len(matrix[0])
    pool = [([entry % modulus for entry in row] + [denominator * residue % modulus], {pos: 1})
            for pos, (row, residue) in enumerate(zip(matrix, residues, strict=True))]
    for column in range(width):
        candidates = ((gcd(row[column], modulus), len(word), pos) for pos, (row, word) in enumerate(pool) if row[column])
        divisor, _, selected = min(candidates, default=(modulus, 0, None))
        if selected is None:
            continue
        pivot, original = pool.pop(selected)
        unit = pow(pivot[column] // divisor, -1, modulus)
        pivot = [unit * entry % modulus for entry in pivot]
        word = {pos: unit * entry % modulus for pos, entry in original.items()}
        tail = []
        for row, terms in pool:
            multiple = row[column] // divisor
            if multiple:
                row = [(value - multiple * entry) % modulus for value, entry in zip(row, pivot, strict=True)]
                terms = dict(terms)
                for pos, entry in word.items():
                    terms[pos] = (terms.get(pos, 0) - multiple * entry) % modulus
            require(not row[column], 'nonzero eliminated column')
            if any(row):
                tail.append((row, terms))
        multiple = modulus // divisor
        row = [multiple * entry % modulus for entry in pivot]
        if any(row):
            tail.append((row, {pos: multiple * entry % modulus for pos, entry in word.items()}))
        pool = tail
    choices = [(sum(value != 0 for value in terms.values()), pos) for pos, (row, terms) in enumerate(pool) if row[-1]]
    if not choices:
        return None
    terms = {pos: value for pos, value in pool[min(choices)[1]][1].items() if value}
    require(all(sum(value * matrix[pos][col] for pos, value in terms.items()) % modulus == 0 for col in range(width)),
            'separator does not kill the Eisenstein numerator')
    character = sum(value * residues[pos] for pos, value in terms.items()) % 4
    require(character and 2 * character % 4 == 0, 'claimed separator does not detect a quadratic class')
    return modulus, sorted(terms.items()), character


def compute(mutation, key_only):
    def parity(value, prime):
        symbol = pow(value, (prime - 1) // 2, prime)
        require(symbol in (1, prime - 1), 'nonunit in Euler criterion')
        return int(symbol != 1)

    group = tuple(unit for unit in surface_lib['units'](level)
                  if sum(parity(unit, prime) for prime in (primes[:2] if mutation else primes)) % 2 == 0)
    generators = binary['generators'](level, group)
    require(level - 1 in group and 2 * len(group) == prod(prime - 1 for prime in primes), 'wrong signed index')
    images = [len({(unit % first, unit % last) for unit in group}) for first, last in combinations(primes, 2)]
    require(images == [(first - 1) * (last - 1) for first, last in combinations(primes, 2)],
            'a two-coordinate projection is not full')
    roots = [unit for unit in group if (unit * unit + 1) % level == 0]
    require(not roots, 'elliptic test was not vacuous')
    rows, order, doubles, allowed, relations, characters = binary['labels'](level, group, generators)
    representatives = sorted({min(binary['labelsum'](label, relation) for relation in relations) for label in allowed})
    print('N', level, 'generators with global sign', generators, '|H|', len(group), 'pair images', images, 'elliptic roots', roots)
    print('relations (conductor, folded order, sign mask)', rows, 'eligible', len(allowed), 'relations', len(relations),
          '|E2|', order, '|2E2|', doubles, 'cosets', representatives, flush=True)
    faces = []
    for first, last in combinations(primes, 2):
        lower = first * last
        projection = tuple(sorted({unit % lower for unit in group}))
        faces.append(binary['labels'](lower, projection, binary['generators'](lower, projection))[1])
    require(faces == [1, 1, 1], 'a proper face already has binary excess')
    print('proper two-prime rational binary orders', faces)
    if key_only:
        return
    curve = binary['Surface'](level, generators)
    section = surface_lib['sections']
    original = section.__globals__['trial']
    section.__globals__['trial'] = binary['trial']
    try:
        denominator, matrix, hecke = section(curve)
    finally:
        section.__globals__['trial'] = original
    actions = curve.permutations()
    orbits, terms, witnesses = surface_lib['compare'](denominator, matrix, actions, 2)
    require(len(terms) == 1, 'missing dyadic factors')
    prime, geometric, moved, stable, index = terms[0]
    require(prime == 2 and geometric == moved * stable * index, 'order identity failed')
    print('genus', curve.genus, 'cusps', len(curve.cusps), 'orbits', orbits, 'Hecke', hecke, 'denominator', denominator)
    print('log2(geometric,joint displacement,fixed,stable)', tuple(value.bit_length() - 1 for value in
          (geometric, moved, geometric // moved, stable)), 'fixed/stable', index, flush=True)
    for divisor in witnesses:
        print('FIXED NONSTABLE DIVISOR', [(cusp, coeff) for cusp, coeff in zip(curve.cusps, divisor, strict=True) if coeff], flush=True)
    suborder, full, witness = binary['SOC']['evaluate'](denominator, matrix, actions)
    print('socle preimage/stable', full // suborder, flush=True)
    if witness is not None:
        print('SOCLE WITNESS', [(cusp, coeff) for cusp, coeff in zip(curve.cusps, witness, strict=True) if coeff], flush=True)
    require(suborder == stable and (not witnesses) == (index == 1) == (witness is None) == (full == stable),
            'two finite subgroup computations are incompatible')
    require(order % index == 0, 'geometric kernel exceeds rational labels')
    wind = run_path(str(Path(__file__).with_name('winding.py')))
    loops = wind['loops'](curve)
    for weight, mask in representatives:
        if (weight, mask) == (0, 0):
            continue
        residues = [(3 * weight * phase + 2 * characters[mask][unit]) % 4 for unit, phase in loops]
        certificate = separator(matrix, residues, denominator)
        require((certificate is None) == (index == order), 'separator and joint displacement give different kernels')
        print('label', (weight, mask), 'separator (modulus, zero-based dual chords and coefficients, phase mod 4)', certificate)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--drop-face', action='store_true')
    parser.add_argument('--key-only', action='store_true')
    arguments = parser.parse_args()
    try:
        compute(arguments.drop_face, arguments.key_only)
    except ValueError as error:
        print('REFUSED:', error)
        raise SystemExit(2)
