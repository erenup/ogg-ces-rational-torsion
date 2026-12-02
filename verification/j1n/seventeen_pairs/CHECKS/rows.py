"""Native fixed-pairing two-point Jacobians: integral cusp groups and upper bounds."""

from argparse import ArgumentParser
from itertools import count, islice
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
SYMBOLS = run_path(str(HERE / 'operators.py'))
RED = run_path(str(HERE / 'annihilators.py'))
CERT, FAREY = SYMBOLS['CERT'], SYMBOLS['FAREY']
need, divide = SYMBOLS['need'], SYMBOLS['divisible']
image, action = SYMBOLS['image'], SYMBOLS['action']
CASES = sorted({(mark, second) for mark in range(3, 9)
                for second in range(mark, 64 // mark + 1, mark)} | {(6, 12)})
PUBLISHED = {(3, 9): [3, 3], (4, 8): [2, 4], (6, 6): [2, 6],
             (3, 15): [3, 3, 24, 96, 96]}
PUBLISHED_STABLE = {(3, 18): [3, 3, 3, 3, 63, 63, 63], (6, 12): [6, 12, 12, 12, 24, 24],
                    (4, 16): [2, 2, 2, 4, 4, 20, 40, 40, 80]}


def primes(mark, level, number):
    return list(islice((value for value in count(3, 2) if (value - 1) % mark == 0
                       and level % value and SYMBOLS['prime'](value)), number))


def field_and_surface(mark, second):
    level = mark * second
    units = SYMBOLS['units'](level)
    diamond = tuple(unit for unit in units if unit % second in (1, second - 1))
    need(len(diamond) == 2 * mark, 'wrong geometric degree')
    curve = SYMBOLS['Surface'](level, diamond)
    orbits, generators = curve.orbits(mark)
    field = [unit for unit in units if unit % mark == 1]
    need(level - 1 not in field, 'complex conjugation in native Galois group')
    need(len(field) * len(SYMBOLS['units'](mark)) == len(units), 'wrong cyclotomic kernel')
    need(all(len(orbit) == 1 for orbit in orbits) or mark != second, 'nonrational full-level cusp')
    return curve, orbits, generators


def cusp_data(curve, mark, orbits, generators):
    splitters = primes(curve.level, curve.level, 2)
    denominator, periods = CERT['periods'](curve, splitters[0])
    need((denominator, periods) == CERT['periods'](curve, splitters[1]), 'second period solve disagrees')
    raw = [[0] + [entry % denominator for entry in row] for row in periods]
    stable = SYMBOLS['orbit_matrix'](raw, orbits)
    lower = image(stable, denominator)
    point_base = curve.fricke[0]
    transported = [tuple(curve.fricke[index] for index in orbit) for orbit in orbits]
    independent = {tuple(sorted({curve.permutation(unit, True)[index] for unit in SYMBOLS['units'](curve.level)
                                if unit % mark == 1})) for index in range(len(curve.cusps))}
    need({tuple(sorted(orbit)) for orbit in transported} == independent, 'point and mu cusp orbits differ')
    point_raw = [[entry - row[point_base] for entry in row] for row in raw]
    need(image(SYMBOLS['orbit_matrix'](point_raw, transported), denominator) == lower,
         'Fricke transport changes stable factors')
    geometric = prod(image(raw, denominator))
    differences = [[row[permutation[index]] - entry for index, entry in enumerate(row)]
                   for permutation in generators for row in raw]
    fixed = divide(geometric, prod(image(differences, denominator)) if differences else 1)
    need(fixed % prod(lower) == 0, 'stable divisors escape fixed geometric classes')
    return denominator, raw, stable, lower, geometric, fixed


def admissible(mark, level, probe):
    need(probe > 2 and SYMBOLS['prime'](probe) and level % probe and (probe - 1) % mark == 0,
         'bad or nonsplit Hecke prime')


def kills(matrix, columns, modulus, description):
    need(not any(map(any, action(matrix, columns, modulus))), description)


def check_local(stack, upper, rank):
    for prime, valuation in CERT['factor'](max(upper, default=1)):
        power = valuation + 1
        vals, _, _ = FAREY['diagonal'](stack, prime, power)
        need(len(vals) == rank and all(value < power for value in vals), 'truncated local Smith bound')
        need(sorted(prime ** val for val in vals if val) ==
             [factor for entry in upper if (factor := gcd(entry, prime ** power)) > 1],
             'local Smith factors differ')


def specialization_index(curve, denominator, raw, geometric, probe, degree, points, index):
    permutation = curve.permutation(pow(probe, degree, curve.level))
    differences = [[row[other] - entry for entry, other in zip(row, permutation)] for row in raw]
    local_cusps = divide(geometric, prod(image(differences, denominator)))
    if probe == 2:
        points //= points & -points
        local_cusps //= local_cusps & -local_cusps
        return (index & -index) * gcd(index // (index & -index), divide(points, local_cusps))
    return gcd(index, divide(points, local_cusps))


def square_count(base, change):
    plus = [[entry + 2 * change[row][col] for col, entry in enumerate(values)]
            for row, values in enumerate(base)]
    det2 = abs(SYMBOLS['determinant'](base) * SYMBOLS['determinant'](plus))
    points = isqrt(det2)
    need(points > 0 and points ** 2 == det2, 'nonsquare degree-two point determinant')
    return points


def conjugate_bound(curve, mark, stack, modulus, denominator, raw, stable, geometric, fixed, bound):
    rank = 2 * curve.genus
    star = CERT['operator'](curve, [(-1, 0, 0, 1, 1)])
    conjugates = curve.permutation(curve.level - 1)
    need(action(star, raw, denominator) == [[row[index] for index in conjugates] for row in raw],
         'wrong conjugation on geometric cusps')
    probes = list(islice((probe for probe in count(2) if curve.level % probe and
                         (probe + 1) % mark == 0 and SYMBOLS['prime'](probe)), 6))
    used, counts, stack = [], [], stack[:]
    for probe in probes:
        base = SYMBOLS['upper_operator'](curve, probe)
        change = CERT['operator'](curve, [(probe, 0, 0, probe, 1), (1, 0, 0, 1, probe)])
        product = CERT['matmul'](change, star)
        scalar = (modulus & -modulus) if probe == 2 else 1
        adjusted = [[scalar * (entry + change[row][col] - product[row][col])
                     for col, entry in enumerate(values)] for row, values in enumerate(base)]
        kills(adjusted, stable, denominator, 'conjugate probe loses a native divisor')
        stack.extend(adjusted)
        used.append(probe)
        points = square_count(base, change)
        counts.append((probe, 2, points))
        if probe == 2:
            points *= bound & -bound
        bound = gcd(bound, points)
        upper = [value for value in SYMBOLS['smith_mod'](stack, modulus) if value > 1]
        hecke_order = prod(upper)
        inside = divide(geometric, prod(image(action(stack, raw, denominator), denominator)))
        need(inside % fixed == 0, 'fixed cusps escape conjugate test')
        bound = gcd(bound, fixed * divide(hecke_order, inside))
        need(bound % fixed == 0, 'conjugate bound excludes a fixed cusp class')
        if bound == fixed:
            break
    check_local(stack, upper, rank)
    return ','.join(map(str, used)), upper, bound, stack, counts


def terminal_tests(stack, upper, denominator, raw, stable, bound, fixed):
    order = prod(image(stable, denominator))
    tests = []
    if fixed != order:
        return '-', bound
    for prime, index_power in CERT['factor'](divide(bound, order)):
        cusp_part = next((power for divisor, power in CERT['factor'](denominator) if divisor == prime), 0)
        top_part = next(power for divisor, power in CERT['factor'](upper[-1]) if divisor == prime)
        power = max(cusp_part, top_part) + 1
        modulus, unit = prime ** power, denominator // prime ** cusp_part
        scale = prime ** (power - cusp_part) * pow(unit, -1, modulus)
        geom, lower = ([[scale * value % modulus for value in row] for row in matrix] for matrix in (raw, stable))
        annihilator, _ = RED['null'](FAREY['transpose'](lower), prime, power)
        need(prod(image(annihilator, modulus)) * prod(image(lower, modulus)) == modulus ** len(raw),
             'incomplete cusp annihilator')
        terminal = stack + [[prime * entry for entry in row] for row in annihilator]
        all_terminal = prod(SYMBOLS['smith_mod'](terminal, modulus))
        in_geom = divide(prod(image(geom, modulus)), prod(image(action(terminal, geom, modulus), modulus)))
        quotient = divide(all_terminal, in_geom)
        tests.append(f'{prime}:{quotient}')
        if quotient == 1:
            bound //= prime ** index_power
    return ','.join(tests) or '-', bound


def native(mark, second):
    curve, orbits, generators = field_and_surface(mark, second)
    counts = f'{sum(len(orbit) == 1 for orbit in orbits)}/{len(orbits)}/{len(curve.cusps)}'
    if not curve.genus:
        return (mark, second, 0, counts, '-', '-', 1, 1, 1, 1, 1, 1, '-', 1, 1, '-', 1, '-', 1, 'genus-zero')
    denominator, raw, stable, lower, geometric, fixed = cusp_data(curve, mark, orbits, generators)
    order = prod(lower)
    modulus, point_bound, stack, used, residue_counts = 0, 0, [], [], []
    for probe in primes(mark, curve.level, 6):
        admissible(mark, curve.level, probe)
        operator = SYMBOLS['upper_operator'](curve, probe)
        kills(operator, stable, denominator, 'Hecke operator loses a native divisor')
        stack.extend(operator)
        used.append(probe)
        count_points = SYMBOLS['reduction_order'](curve, probe, operator)
        residue_counts.append((probe, 1, count_points))
        point_bound = gcd(point_bound, count_points)
        modulus = gcd(modulus, count_points ** 2)
        if len(used) < 2:
            continue
        upper = [value for value in SYMBOLS['smith_mod'](stack, modulus) if value > 1]
        if prod(upper) == order:
            break
    check_local(stack, upper, 2 * curve.genus)
    hecke_order = prod(upper)
    inside = divide(geometric, prod(image(action(stack, raw, denominator), denominator)))
    need(inside % fixed == 0, 'fixed geometric classes escape the Hecke stack')
    bound = gcd(point_bound, fixed * divide(hecke_order, inside))
    need(bound % fixed == 0 and hecke_order % bound == 0, 'inconsistent torsion bound')
    further, refined_upper, new_bound = '-', upper, bound
    if bound > fixed:
        further, refined_upper, new_bound, stack, added = conjugate_bound(curve, mark, stack, modulus, denominator,
                                                                         raw, stable, geometric, fixed, bound)
        residue_counts.extend(added)
    ratios, terminal_bound = terminal_tests(stack, refined_upper, denominator, raw, stable, new_bound, fixed)
    index = divide(terminal_bound, fixed)
    cuts = []
    for probe, degree, points in residue_counts:
        if index == 1:
            break
        reduced = specialization_index(curve, denominator, raw, geometric, probe, degree, points, index)
        if reduced < index:
            cuts.append(f'{probe}^{degree}:{reduced}')
        index = reduced
    already = {probe for probe, degree, points in residue_counts}
    for probe in range(2, 152):
        if index == 1:
            break
        if probe in already or curve.level % probe == 0 or not SYMBOLS['prime'](probe):
            continue
        if probe % mark not in (1, mark - 1):
            continue
        base = SYMBOLS['upper_operator'](curve, probe)
        degree = 1 if probe % mark == 1 else 2
        if degree == 1:
            points = SYMBOLS['reduction_order'](curve, probe, base)
        else:
            change = CERT['operator'](curve, [(probe, 0, 0, probe, 1), (1, 0, 0, 1, probe)])
            points = square_count(base, change)
        reduced = specialization_index(curve, denominator, raw, geometric, probe, degree, points, index)
        if reduced < index:
            cuts.append(f'{probe}^{degree}:{reduced}')
        index = reduced
    final = fixed * index
    if mark == second:
        need(order == fixed == geometric, 'full-level cusps must be individually native')
    key = (mark, second)
    if key in PUBLISHED_STABLE:
        need(lower == PUBLISHED_STABLE[key], 'published stable-divisor factors differ')
    if key in PUBLISHED:
        need(lower == PUBLISHED[key] and fixed == order, 'published native torsion differs')
    if fixed > order:
        comparison = 'additional fixed cusps'
    elif final == order:
        comparison = 'kernel' if hecke_order == order else 'refined bound'
    else:
        comparison = 'upper bound'
    return (mark, second, curve.genus, counts, ','.join(map(str, used)), ','.join(map(str, lower)) or '-',
            order, fixed, hecke_order, inside, point_bound, bound, further, prod(refined_upper), new_bound,
            ratios, terminal_bound, ','.join(cuts) or '-', final, comparison)


def rejects(operation, message):
    try:
        operation()
    except ValueError as error:
        need(str(error) == message, 'unexpected negative-control failure: ' + str(error))
    else:
        raise ValueError('accepted planted mutation: ' + message)


def controls():
    curve, orbits, _ = field_and_surface(3, 9)
    denominator, paths = CERT['periods'](curve, primes(27, 27, 1)[0])
    raw = [[0] + row for row in paths]
    stable = SYMBOLS['orbit_matrix'](raw, orbits)
    need(image(stable, denominator) == [3, 3], 'native control setup')
    rational = SYMBOLS['orbit_matrix'](raw, curve.orbits(1)[0])
    rejects(lambda: need(image(rational, denominator) == [3, 3], 'wrong Galois field'), 'wrong Galois field')
    star = CERT['operator'](curve, [(-1, 0, 0, 1, 1), (1, 0, 0, 1, -1)])
    rejects(lambda: kills(star, stable, denominator, 'spurious real projector'), 'spurious real projector')
    rejects(lambda: admissible(3, 27, 5), 'bad or nonsplit Hecke prime')
    rejects(lambda: admissible(7, 49, 7), 'bad or nonsplit Hecke prime')
    curve, orbits, _ = field_and_surface(3, 15)
    denominator, paths = CERT['periods'](curve, primes(45, 45, 1)[0])
    stable = SYMBOLS['orbit_matrix']([[0] + row for row in paths], orbits)
    swapped = SYMBOLS['upper_operator'](curve, 7, 'diamond')
    rejects(lambda: kills(swapped, stable, denominator, 'reversed diamond normalization'),
            'reversed diamond normalization')
    print('REJECT wrong Galois field; spurious real projector; inert prime; bad prime; reversed diamond.')
    curve = SYMBOLS['Surface'](9, (1, 8))
    ranks = tuple(len(curve.orbits(field)[0]) - 1 for field in (1, 3))
    need(ranks == (4, 5), 'unit-rank control at level nine')
    curve, _, _ = field_and_surface(7, 7)
    for probe in (29, 43):
        elliptic = 1 + sum((ordinate ** 2 - 4 * abscissa ** 3 - 21 * abscissa ** 2 - 28 * abscissa)
                           % probe == 0 for abscissa in range(probe) for ordinate in range(probe))
        need(elliptic ** 3 == SYMBOLS['reduction_order'](curve, probe, SYMBOLS['upper_operator'](curve, probe)),
             'determinant differs from the cube of the Klein elliptic count')
    print('CHECK X1(9) unit ranks Q/native = 4/5; Klein elliptic quotient cubes match at 29 and 43.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--pair', type=int, nargs=2)
    args = parser.parse_args()
    selected = [tuple(args.pair)] if args.pair else CASES
    need(all(pair in CASES for pair in selected), 'pair outside declared range')
    need(set(PUBLISHED) | set(PUBLISHED_STABLE) <= set(CASES), 'missing literature control')
    print('M\tN\tg\tsingle/orbits/cusps\tr\tstable factors\tC\tCfixed\tHecke\tHecke-in-Cgeom\t'
          'Frob-gcd\tsplit-bound\tconjugate-r\tcombined-Hecke\tcombined-bound\tterminal-ratios\t'
          'terminal-bound\tlocal-cusp-cuts\tfinal-bound\tcomparison', flush=True)
    for mark, second in selected:
        print('\t'.join(map(str, native(mark, second))), flush=True)
    controls()


if __name__ == '__main__':
    main()
