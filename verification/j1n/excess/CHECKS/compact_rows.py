"""Compare fixed cusp classes with cusp-orbit sums by compact Abel--Jacobi periods."""

from functools import lru_cache
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PRIMARY = run_path(str(HERE / 'primary_data.py'))
LIB = HERE / 'lib'
GEOMETRY = run_path(str(LIB / 'surface.py'))
FAREY = GEOMETRY['FAREY']
need = PRIMARY['need']


class SplitSurface(GEOMETRY['Surface']):
    def scalar_prime(self, prime):
        need(prime > 1 and gcd(prime, self.level) == 1, 'bad reduction')
        matrices = [(*matrix, 1) for matrix in FAREY['heilbronn'](prime)]
        matrices.append((1, 0, 0, 1, -1 - prime))
        (compact, boundary), (paths, cusp_action) = self.operator(matrices)
        need(not any(map(any, boundary + cusp_action)), 'nonscalar action on boundary')
        return list(map(list, zip(*compact))), list(map(list, zip(*paths)))


def reduce_primary(denominator, periods, prime):
    power, modulus = 0, 1
    while denominator % (modulus * prime) == 0:
        power, modulus = power + 1, modulus * prime
    scalar = pow(denominator // modulus, -1, modulus)
    return power, [[0] + [entry * scalar % modulus for entry in row] for row in periods]


def image_log(matrix, prime, power):
    if not power or not matrix or not matrix[0]:
        return 0
    return FAREY['log_image'](matrix, prime, power)


def dyadic_periods(curve, prime, precision=48):
    compact, paths = curve.scalar_prime(prime)
    vals, moved, columns = FAREY['diagonal'](compact, 2, precision, payload=paths, track=True)
    need(len(vals) == len(compact) and 2 * max(vals) < precision, 'insufficient 2-adic precision')
    bound = 1 << max(vals)
    scaled = [[(bound >> val) * entry % bound for entry in row] for val, row in zip(vals, moved)]
    matrix = [[sum(coeff * entry for coeff, entry in zip(row, col)) % bound for col in zip(*scaled)]
              for row in zip(*columns)]
    common = gcd(bound, *(entry for row in matrix for entry in row))
    return bound // common, [[entry // common for entry in row] for row in matrix]


def compare(curve, conductor, periods, prime, mutation=''):
    power, matrix = reduce_primary(*periods, prime)
    orbits, permutations = curve.orbits(conductor)
    differences = [[row[perm[idx]] - value for idx, value in enumerate(row)]
                   for perm in permutations for row in matrix]
    if mutation == 'omit Galois':
        differences = []
    if mutation == 'individual cusps':
        orbits = [(idx,) for idx in range(len(curve.cusps))]
    stable = [[sum(row[idx] for idx in orbit) for orbit in orbits] for row in matrix]
    geometric = image_log(matrix, prime, power)
    discarded = image_log(differences, prime, power)
    fixed = geometric - discarded
    stable_log = image_log(stable, prime, power)
    need(0 <= stable_log <= fixed <= geometric, 'stable classes not fixed')
    need(stable_log == fixed, 'fixed and stable cusp groups differ')
    return geometric, discarded, fixed, stable_log


@lru_cache(None)
def periods_at(level, generator, prime):
    curve = SplitSurface(level, tuple(sorted(PRIMARY['generated'](level, [generator]))))
    return curve, GEOMETRY['CERT']['periods'](curve, prime)


def main():
    for level, generator, first, second in ((85, 2, 89, 101), (445, 3, 11, 71)):
        curve, periods = periods_at(level, generator, first)
        need(periods == periods_at(level, generator, second)[1], 'two period inversions disagree')
        pow_two, matrix = reduce_primary(*periods, 2)
        need((1 << pow_two, [row[1:] for row in matrix]) == dyadic_periods(curve, first),
             'local inversion differs from exact rational periods')
        need(PRIMARY['counts'](level, frozenset(curve.subgroup))[0] == 2, 'missing rational binary class')
        result = compare(curve, 1, periods, 2)
        print('N generator genus cusps Hecke denominator (log2 geometric, movement, fixed, stable):',
              level, generator, curve.genus, len(curve.cusps), (first, second), periods[0], result)
        if level == 85:
            for mutation in ('omit Galois', 'individual cusps'):
                try:
                    compare(curve, 1, periods, 2, mutation)
                except ValueError as error:
                    need(str(error) in ('fixed and stable cusp groups differ', 'stable classes not fixed'),
                         'unrelated control failure')
                    print('REJECT', mutation, ':', error)
                else:
                    raise ValueError('accepted incorrect geometric/stable group')
    original = PRIMARY['generated'](697, [3])
    enlarged = set(original)
    for member in GEOMETRY['units'](697):
        enlarged = PRIMARY['extend'](697, enlarged, pow(member, 128, 697))
    need(len(enlarged) == 5 * len(original) and PRIMARY['counts'](697, frozenset(enlarged))[:2] == (4, 4),
         'not the odd-degree quartic transfer')
    curve = SplitSurface(697, tuple(sorted(enlarged)))
    periods = dyadic_periods(curve, 271)
    need(periods == dyadic_periods(curve, 353), 'two quartic-row local inversions disagree')
    print('697 <sign,3> after degree 5: genus cusps binary denominator, group logs:',
          curve.genus, len(curve.cusps), periods[0], compare(curve, 1, periods, 2))


if __name__ == '__main__':
    main()
