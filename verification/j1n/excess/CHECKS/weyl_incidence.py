"""Cubic cases; signed Siegel relations and their Weyl obstruction."""

from csv import DictReader
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
SF = run_path(str(HERE / 'principal.py'))
need, generate = SF['need'], SF['generate']


def fold(value, modulus):
    return min(value % modulus, -value % modulus)


def character_quotient(level, group):
    primes = SF['prime_divisors'](level)
    need(len(primes) == 2, 'not a two-prime row')
    kernels = {value for value in group if any(fold(value, prime) == 1 for prime in primes)}
    kernel = generate(level, kernels)
    order, rem = divmod(len(group), len(kernel))
    need(not rem, 'kernel not a subgroup')
    if order > 1:
        need(any(len(generate(level, (*kernel, value))) == len(group) for value in group), 'noncyclic quotient')
    need(all(pow(value, -1, level) in group and value * pow(value, -1, level) % level in kernel
             for value in group), 'Weyl action not negation on common quotient')
    return order


def check_key(level, generators, certificate):
    group = generate(level, (-1, *generators))
    primes = SF['prime_divisors'](level)
    sizes = [len({fold(value, prime) for value in group}) for prime in primes]
    roots = [value for value in group if (value*value + value + 1) % level == 0]
    need(level % 2 and level % 9 and not roots and all(size % 3 == 0 for prime, size in zip(primes, sizes) if prime != 3),
         'cubic formula hypotheses do not hold')
    if certificate is not None:
        local = [part.split(':') for part in certificate['p:A:image_delta:stable:F/stable'].split(';') if part != '-']
        need(certificate['verdict'] == 'EQUAL' and all(int(ratio) == 1 and int(total) == int(move)*int(stable)
             for _, total, move, stable, ratio in local), 'failed principal-lattice certificate')
    if 3 in primes:
        need(certificate is not None, 'in-level row has no geometric test')
        result = 'in-level; principal lattice'
        obstruction = '-'
    else:
        order = character_quotient(level, group)
        obstruction = str(order)
        result = 'Weyl + principal lattice' if certificate is not None else 'Weyl'
    return len(group), ','.join(map(str, sizes)), obstruction, result


def controls():
    level, first, second = 15, 3, 5
    def point(horizontal, vertical):
        return min((horizontal % level, vertical % level), (-horizontal % level, -vertical % level))
    indices = sorted({point(horizontal, vertical) for horizontal in range(level) for vertical in range(level)} - {(0, 0)})
    cusps = [pair for pair in indices if gcd(*pair, level) == 1]
    orders = {pair: [level**2 + 6*residue*(residue-level) for horizontal, vertical in cusps
                     for residue in [(pair[0]*horizontal + pair[1]*vertical) % level]] for pair in indices}
    def test(terms):
        if any(sum(coefficient * orders[pair][column] for coefficient, pair in terms) for column in range(len(cusps))):
            raise ValueError('nonzero cusp order of a proposed relation')
    count = 0
    for prime in (first, second):
        sources = [pair for pair in indices if all(not value % prime for value in pair)]
        test([(1, pair) for pair in sources])
        for target in sources:
            lifts = [pair for pair in indices if point(prime*pair[0], prime*pair[1]) == target]
            need(len(lifts) == prime**2, 'bad distribution fibre')
            relation = [(1, target), *((-1, pair) for pair in lifts)]
            test(relation)
            count += 1
    try:
        test(relation[:-1])
    except ValueError:
        pass
    else:
        raise ArithmeticError('corrupted relation was not rejected')
    print(f'control N=15: {count} individual distribution fibres, both single-conductor norms, altered fibre rejected')
    try:
        check_key(133, (2,), {'verdict': 'EQUAL', 'p:A:image_delta:stable:F/stable': '3:243:9:27:3'})
    except (ValueError, ArithmeticError, RuntimeError):
        print('planted nontrivial fixed/stable index: rejected')
    else:
        raise ArithmeticError('accepted planted ratio')


def main():
    with SF['SURVEY'].open() as source:
        keys = [(int(row['N']), tuple(map(int, row['H_generators'].split(',')))[1:])
                for row in DictReader(source, delimiter='\t') if row['E'] == '3']
    certificates = {}
    for name in ('outputs/principal.normal.tsv', 'outputs/principal.extended.normal.tsv'):
        with (HERE / name).open() as source:
            for row in DictReader(source, delimiter='\t'):
                key = (int(row['N']), tuple(map(int, row['gens_plus_sign'].split(','))))
                need(key not in certificates, 'duplicate principal lattice row')
                certificates[key] = row
    need(len(set(keys)) == 26 and sum(level % 3 != 0 for level, _ in keys) == 16, 'wrong cubic survey scope')
    print('N\tgenerators\t|H|\tlocal_folded_orders\tcommon_quotient_order\tgeometric_exclusion')
    for level, generators in [*keys, (949, (33,)), (7081, (44,))]:
        key = (level, generators)
        need(key in certificates or level == 7081, 'missing independent geometric test')
        print(level, ','.join(map(str, generators)), *check_key(level, generators, certificates.get(key)), sep='\t')
    controls()


if __name__ == '__main__':
    main()
