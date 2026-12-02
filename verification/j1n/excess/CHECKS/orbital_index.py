"""Exact local obstruction to replacing an actual unit by an invariant Siegel product."""

from argparse import ArgumentParser
from csv import DictReader
from itertools import product
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
SF = run_path(str(HERE / 'principal.py'))
need = SF['need']


def valuation(number, prime):
    need(number > 0, 'valuation of a nonpositive integer')
    result = 0
    while number % prime == 0:
        result += 1
        number //= prime
    return result


def cusp_widths(surface):
    level = surface.level
    group = set(surface.group)
    divisors = [value for value in range(1, level + 1) if level % value == 0]
    widths = [next(value for value in divisors if down*down*value % level == 0 and
                   (1 - top*down*value) % level in group) for top, down in surface.cusps]
    need(sum(widths) == len(surface.pairs), 'cusp widths do not exhaust the Manin edges')
    return widths


def orbit_rows(surface, brute=False):
    level = surface.level
    widths = cusp_widths(surface)
    excluded = {(0, 0)}
    rows, total = [], 0
    for first in range(level):
        common = gcd(first, level)
        length = level // common
        for second in range(common):
            if (first, second) in excluded:
                continue
            labels = {(unit*first % level, pow(unit, -1, level)*second % common) for unit in surface.group}
            need(not excluded.intersection(labels), 'overlapping upper triangular orbits')
            excluded.update(labels)
            sign = 1 if (2*first) % level == (2*second) % level == 0 else 2
            signed_size, remainder = divmod(length*len(labels), sign)
            need(not remainder, 'invalid signed orbit size')
            total += signed_size
            row = []
            for (top, down), width in zip(surface.cusps, widths):
                divisor = gcd(common*down, level)
                value = 0
                for horizontal, vertical in labels:
                    res = (horizontal*top + vertical*down) % divisor
                    value += length * (divisor**2 + 6*res*(res-divisor))
                value, rem = divmod(value, sign)
                need(not rem, 'nonintegral signed sum')
                if brute:
                    indices = {(horizontal, (vertical + common*shift) % level) for horizontal, vertical in labels
                               for shift in range(length)}
                    signed = {min(pair, (-pair[0] % level, -pair[1] % level)) for pair in indices}
                    direct = sum(level**2 + 6*res*(res-level) for horizontal, vertical in signed
                                 for res in [(horizontal*top + vertical*down) % level])
                    need(len(signed) == signed_size and direct == value, 'compressed orbit differs from full orbit')
                row.append(width*value)
            need(sum(row) == 0, 'orbit cusp orders have nonzero degree')
            rows.append(row[1:])
    expected = (level**2 + gcd(level, 2)**2)//2 - 1
    need(total == expected, 'missing signed Siegel index')
    return rows


def orbital_dual(atom_rows, scale, prime):
    width = len(atom_rows[0])
    precision = valuation(scale, prime) + 8
    while precision <= 512:
        values, _, columns = SF['FAREY']['diagonal'](atom_rows, prime, precision, track=True)
        if len(values) == width:
            break
        precision *= 2
    else:
        raise ArithmeticError('could not certify full rank of orbit order lattice')
    need(all(all(sum(entry*val for entry, val in zip(row, col)) % prime**exponent == 0 for row in atom_rows)
             for exponent, col in zip(values, columns) if exponent), 'incorrect orbital dual character')
    return [(exponent - valuation(scale, prime), col) for exponent, col in zip(values, columns)
            if exponent > valuation(scale, prime)]


def defects(orb_chars, period_rows, denominator, prime, powers, expected=None):
    width = len(period_rows[0])
    exponent = valuation(denominator, prime)
    precision = max([exponent, *(power for power, _ in orb_chars)])
    span = SF['LocalSpan'](prime, prime**precision, width)
    unitpart = denominator // prime**exponent
    factor = prime**(precision-exponent)*pow(unitpart, -1, prime**precision)
    periods = [[factor*value % span.modulus for value in row] for row in period_rows]
    order = span.order(periods)
    need(expected is None or order == expected, 'period dual order disagrees with certified geometric cusp group')
    sizes = []
    for mult in range(powers+1):
        extra = [[(prime**(precision-power+mult)*value) % span.modulus for value in col]
                 for power, col in orb_chars if power > mult]
        joint, rem = divmod(span.order([*periods, *extra]) if extra else order, order)
        need(not rem and prime**valuation(joint, prime) == joint, 'joint dual index not a prime power')
        sizes.append(valuation(joint, prime))
    ranks = [left-right for left, right in zip(sizes, sizes[1:])]
    need(all(left >= right for left, right in zip(ranks, [*ranks[1:], 0])), 'invalid Smith multiplicities')
    factors = [prime**power for power in range(1, powers+1)
               for _ in range(ranks[power-1] - (ranks[power] if power < powers else 0))]
    return sizes[0], factors


def do_row(level, generators, powers, certificate):
    surface = SF['Surface'](level, generators)
    atoms = orbit_rows(surface)
    width = len(surface.cusps)-1
    duals = {prime: orbital_dual(atoms, 12*level**2, prime) for prime in powers}
    expected = {int(line.split(':')[0]): int(line.split(':')[1]) for line in
                certificate['p:A:image_delta:stable:F/stable'].split(';') if line != '-'}
    if any(duals.values()):
        denominator, period_rows, _ = SF['sections'](surface)
        need(denominator == int(certificate['period_denominator']), 'changed certified period denominator')
    else:
        denominator, period_rows = 1, [[0]*width]
    for prime, power in powers.items():
        index, factors = defects(duals[prime], period_rows, denominator, prime, power,
                                 expected.get(prime, 1) if any(duals.values()) else None)
        print(level, ','.join(map(str, generators)) or '-', width, len(atoms), prime**power, int(level % prime == 0), index,
              ','.join(map(str, factors)) or '1', sep='\t', flush=True)


def brute_test():
    for level, generators in ((8, ()), (11, ()), (15, (2,)), (16, (7,))):
        orbit_rows(SF['Surface'](level, generators), brute=True)
    print('full unsigned fibres and signed Bernoulli sums checked at 8,11,15,16 including order-two vectors')
    for prime, scale, atoms, periods, denom in ((2, 4, [[32, 0], [0, 16]], [[1, 1]], 2),
                                                (3, 3, [[9, 9], [0, 81]], [[1, 2]], 3)):
        duals = orbital_dual(atoms, scale, prime)
        max_exp = max([valuation(denom, prime), *(exp for exp, _ in duals)])
        modulus = prime**max_exp
        points = [point for point in product(range(modulus), repeat=2) if
                  all(sum(val*entry for val, entry in zip(point, row)) % denom == 0 for row in periods)]
        images = {tuple(sum(val*entry for val, entry in zip(point, row)) * (modulus // prime**exp) % modulus
                        for exp, row in duals) for point in points}
        index, factors = defects(duals, periods, denom, prime, 2)
        multiples = {tuple((prime**2)*val % modulus for val in item) for item in images}
        from math import prod
        need(prime**index == len(images) and prod(factors) * len(multiples) == len(images) and index > 0,
             'planted nontrivial group missed')
        print('planted quotient', prime, factors, 'exact enumeration', len(images))
    try:
        defects([(2, (1, 0))], [[1, 1]], 2, 2, 2, expected=1)
    except (ArithmeticError, RuntimeError, ValueError):
        print('false principal-lattice order rejected')
    else:
        raise ArithmeticError('accepted a false period index')


def main():
    parser = ArgumentParser()
    parser.add_argument('--controls', action='store_true')
    parser.add_argument('--extended', action='store_true')
    parser.add_argument('--row', nargs='+', type=int)
    args = parser.parse_args()
    if args.controls:
        brute_test()
        return
    with SF['SURVEY'].open() as source:
        powers = {(int(row['N']), tuple(map(int, row['H_generators'].split(',')))[1:]): {int(row['E']): 1}
                  for row in DictReader(source, delimiter='\t') if row['E'] != '-'}
    need(len(powers) == 67 and all(set(val) in ({2}, {3}) for val in powers.values()), 'wrong survey')
    keys = list(SF['EXTENDED']) if args.extended else list(powers)
    powers.update({(697, (3,)): {2: 2}, (949, (33,)): {2: 1, 3: 1}, (1040, (83, 187, 203)): {2: 1}})
    if args.row:
        keys = [(args.row[0], tuple(args.row[1:]))]
    certificates = {}
    for name in ('outputs/principal.normal.tsv', 'outputs/principal.extended.normal.tsv'):
        with (HERE / name).open() as source:
            for row in DictReader(source, delimiter='\t'):
                certificates[(int(row['N']), tuple(map(int, row['gens_plus_sign'].split(','))))] = row
    print('N\tgens\trankP\tSiegel_orbits\tm\tin_level\tv_l(total_index)\tunit_obstruction_mod_m', flush=True)
    for key in keys:
        need(key in certificates and key in powers, 'unknown row')
        do_row(*key, powers[key], certificates[key])


if __name__ == '__main__':
    main()
