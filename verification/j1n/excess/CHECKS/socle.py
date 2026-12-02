"""Primary fixed-cusp obstruction, including classes with no prime-order lift."""

from argparse import ArgumentParser
from itertools import count
from math import gcd
from pathlib import Path
from runpy import run_path


SF = run_path(str(Path(__file__).with_name('principal.py')))
need, farey = SF['need'], SF['FAREY']


def pivots(rows, modulus, width):
    matrix = {tuple(value % modulus for value in row) for row in rows}
    need(all(len(row) == width for row in matrix), 'ragged row span')
    zero = (0,)*width
    matrix.discard(zero)
    result, cardinal = [], 1
    for pos in range(width):
        if not matrix:
            break
        divisor, pivot = min(((gcd(row[pos], modulus), row) for row in matrix if row[pos]), default=(modulus, None))
        if pivot is None:
            continue
        matrix.remove(pivot)
        scalar = pow(pivot[pos]//divisor, -1, modulus)
        pivot = tuple(value*scalar % modulus for value in pivot)
        need(pivot[pos] == divisor and not any(pivot[:pos]), 'incorrect pivot')
        result.append(list(pivot))
        work = set()
        for row in matrix:
            mult = row[pos]//divisor
            item = tuple((value-mult*entry) % modulus for value, entry in zip(row, pivot)) if mult else row
            need(not item[pos], 'uneliminated pivot')
            work.add(item)
        if divisor != 1:
            work.add(tuple(value*(modulus//divisor) % modulus for value in pivot))
        work.discard(zero)
        matrix = work
        cardinal *= modulus//divisor
    need(not matrix, 'unfinished row span')
    return result, cardinal


def act(rows, vector, modulus):
    return [sum(left*right for left, right in zip(row, vector, strict=True)) % modulus for row in rows]


def congruence_kernel(rows, width, power, prime):
    modulus = prime**power
    rows, cardinal = pivots(rows, modulus, width)
    if not rows:
        rows = [[0]*width]
    exps, _, change = farey['diagonal'](rows, prime, power, track=True)
    exps.extend([power]*(width-len(exps)))
    kernel = [[(modulus//prime**exp)*value % modulus for value in col] for exp, col in zip(exps, change, strict=True) if exp]
    need(all(not any(act(rows, vec, modulus)) for vec in kernel), 'incorrect congruence kernel')
    need(pivots(kernel, modulus, width)[1]*cardinal == modulus**width, 'incomplete congruence kernel')
    return kernel


def evaluate(denominator, periods, perms, only_short_lifts=False, prime=2):
    need(denominator > 0 and periods and periods[0], 'missing period data')
    width = len(periods[0])
    orbits = SF['orbits_of'](perms, width)
    need(prime in (2,3), 'unsupported obstruction prime')
    modulus, power = 1, 0
    while denominator % (modulus*prime) == 0:
        modulus *= prime
        power += 1
    if modulus == 1:
        return 1, 1, None
    rows, geom = pivots(periods, modulus, width)
    if not rows:
        return 1, 1, None
    diffs = [[row[target-1]-value for target, value in zip(perm[1:], row, strict=True)] for perm in perms for row in rows]
    need(pivots([*rows, *diffs], modulus, width)[1] == geom, 'principal relations not Galois-stable')
    orbit_cols = [[sum(row[idx] for idx in orbit) % modulus for orbit in orbits] for row in rows]
    need(not any(sum(row[idx] for idx in orbit) % modulus for row in diffs for orbit in orbits), 'orbit sums not fixed')
    depth = len(orbits)
    stable = pivots(orbit_cols, modulus, depth)[1]
    constraints = [row+[0]*depth for row in diffs]
    constraints.extend([prime*value for value in row]+[-value for value in orbital] for row, orbital in zip(rows, orbit_cols))
    if only_short_lifts:
        constraints.extend([prime*value for value in row]+[0]*depth for row in rows)
    kernel = congruence_kernel(constraints, width+depth, power, prime)
    images = [act(rows, vector[:width], modulus) for vector in kernel]
    found = pivots(images, modulus, len(rows))[1]
    joined = pivots([*images, *zip(*orbit_cols)], modulus, len(rows))[1]
    need(found == joined, 'stable image missing from socle preimage')
    witness = None
    if found > stable:
        for vector, point in zip(kernel, images, strict=True):
            if pivots([*zip(*orbit_cols), point], modulus, len(rows))[1] == stable:
                continue
            source = vector[:width]
            need(not any(act(diffs, source, modulus)) and [(prime*val) % modulus for val in point] == act(orbit_cols, vector[width:], modulus), 'invalid socle witness')
            unit = denominator//modulus
            lifted = [unit*value for value in source]
            witness = [-sum(lifted), *lifted]
            break
        need(witness is not None, 'no nonstable geometric witness')
    quotient, remainder = divmod(found, stable)
    while quotient and not quotient % prime:
        quotient //= prime
    need(not remainder and quotient == 1, 'not a primary socle')
    return stable, found, witness


def direct(curve, relative=False):
    nrows, cusps = len(curve.chords), len(curve.cusps)
    if not curve.genus or cusps == 1:
        return 1, [[0]*(cusps-1)], 0
    tree = farey['spanning'](curve.boundaries, cusps)
    chords = sorted(set(range(nrows))-{edge for _, _, edge, _ in tree[1:]})
    need(len(chords) == 2*curve.genus, 'wrong compact genus')
    paths = [[0]*nrows for _ in range(cusps)]
    for child, parent, edge, sign in tree[1:]:
        paths[child] = paths[parent][:]
        paths[child][edge] += sign
    for idx, path in enumerate(paths):
        need(curve.boundary(path) == [int(pos == idx)-int(pos == 0) for pos in range(cusps)], 'tree path boundary')
    compact = []
    for edge in chords:
        start, end = curve.boundaries[edge]
        vector = [left-right+int(idx == edge) for idx, (left, right) in enumerate(zip(paths[start], paths[end]))]
        need(not any(curve.boundary(vector)), 'bad compact basis')
        compact.append(vector)
    prime = next(test for test in count(curve.level+1, curve.level) if farey['BASE']['is_prime'](test))
    def shifted(vector):
        result = [value-(prime+1)*orig for value, orig in zip(curve.hecke(prime, vector), vector, strict=True)]
        need(not any(curve.boundary(result)), 'split Hecke not scalar on cusp boundary')
        return [result[idx] for idx in chords]
    lhs, rhs = ([[*col] for col in zip(*map(shifted, family))] for family in (compact, paths[1:]))
    denominator, inverse = SF['inverse'](lhs)
    rows = [act([list(col) for col in zip(*rhs)], row, denominator) for row in inverse]
    exact = [[sum(left*right for left, right in zip(row, col)) for col in zip(*rhs)] for row in inverse]
    need([[sum(left*right for left, right in zip(row, col)) for col in zip(*exact)] for row in lhs]
         == [[denominator*val for val in row] for row in rhs], 'direct compact solve failed')
    if relative:
        rows=[[denominator*path[idx]-sum(coef*cycle[idx] for cycle,coef in zip(compact,col))
               for path,col in zip(paths[1:],zip(*exact),strict=True)] for idx in range(nrows)]
        for idx,col in enumerate(zip(*rows),1):
            need(curve.boundary(col)==[denominator*(int(pos==idx)-int(pos==0)) for pos in range(cusps)] and not any(shifted(col)),
                 'direct relative section does not split Hecke and boundary')
    common = gcd(denominator, *(gcd(*row) for row in rows))
    return denominator//common, [[value//common for value in row] for row in rows], prime


def controls():
    swap = [[0, 2, 1]]
    for rows, expected in (([[1,-1]], (1,2)), ([[1,1]], (2,4))):
        stable, full, witness = evaluate(4, rows, swap)
        need((stable,full) == expected and witness is not None, 'missed positive control')
        print('POSITIVE toy', rows, 'C,W', stable, full, 'divisor', witness)
    short = evaluate(4, [[1,1]], swap, only_short_lifts=True)
    need(short[:2] == (2,2) and short[2] is None, 'short-lift control ineffective')
    print('REJECT testing only order-two lifts: misses fixed odd residue mod 4')
    try:
        evaluate(4, [[1,2]], swap)
    except ValueError as error:
        need(str(error) == 'principal relations not Galois-stable', 'wrong control refusal')
        print('REJECT', str(error))
    else:
        raise ValueError('accepted corrupted cusp action')
    need(pivots([[2,1]],4,2)[1] == 4, 'pivot-wrap control failed')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--level', type=int)
    parser.add_argument('--prime', type=int, choices=(2,3), default=2)
    parser.add_argument('--adjoin', type=int, nargs='*', default=[])
    parser.add_argument('--controls', action='store_true')
    args = parser.parse_args()
    if args.controls:
        controls()
    else:
        need(args.level is not None and args.level > 0 and all(gcd(unit,args.level) == 1 for unit in args.adjoin), 'supply a positive level and unit generators')
        if args.level <= 5:
            print('genus zero; C = W = 1')
        else:
            curve = SF['Surface'](args.level, args.adjoin)
            den, matrix, prime = direct(curve)
            result = evaluate(den, matrix, curve.permutations(), prime=args.prime) if len(curve.cusps)>1 else (1,1,None)
            print('DIRECT',curve.level,'H',curve.group,'ell',args.prime,'split Hecke',prime,'den',den,'C,W,socle orders',result[0],result[1],result[1]//result[0])
            if result[2] is not None:
                print('POSITIVE DIVISOR', [(cusp,val) for cusp,val in zip(curve.cusps,result[2],strict=True) if val])
