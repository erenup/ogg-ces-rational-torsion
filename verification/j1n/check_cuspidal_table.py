"""Verify or regenerate the electronic table of stable cuspidal divisor classes."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from math import gcd, prod
from pathlib import Path


HEADER = 'N\torder\tinvariant_factors\tcusps\tGalois_orbits'


def need(condition, message):
    if not condition:
        raise ValueError(message)


def extended_gcd(first, second):
    older, newer = first, second
    left, next_left, right, next_right = 1, 0, 0, 1
    while newer:
        quotient, remainder = divmod(older, newer)
        older, newer = newer, remainder
        left, next_left = next_left, left - quotient * next_left
        right, next_right = next_right, right - quotient * next_right
    return older, left, right


def unit_normalizer(value, modulus):
    divisor = gcd(value, modulus)
    reduced = modulus // divisor
    unit = pow(value // divisor, -1, reduced)
    coprime = divisor
    while (common := gcd(coprime, reduced)) != 1:
        coprime //= common
    unit += reduced * ((1 - unit) * pow(reduced, -1, coprime) % coprime)
    need(gcd(unit, modulus) == 1 and unit * value % modulus == divisor % modulus,
         'nonunit Smith normalization')
    return unit, divisor


def smith_mod(rows, modulus):
    height = len(rows)
    width = len(rows[0]) if height else 0
    need(modulus > 0 and all(len(row) == width for row in rows), 'invalid Smith input')
    size = min(height, width)
    if modulus == 1:
        return [1] * size
    work = [[entry % modulus for entry in row] for row in rows]
    output = []
    for pivot in range(size):
        choice, best = None, modulus
        for ridx in range(pivot, height):
            for cidx in range(pivot, width):
                value = work[ridx][cidx]
                if value and (divisor := gcd(value, modulus)) < best:
                    choice, best = (ridx, cidx), divisor
                    if best == 1:
                        break
            if best == 1:
                break
        if choice is None:
            output.extend([modulus] * (size - pivot))
            break
        ridx, cidx = choice
        work[pivot], work[ridx] = work[ridx], work[pivot]
        if cidx != pivot:
            for row in work[pivot:]:
                row[pivot], row[cidx] = row[cidx], row[pivot]
        base = work[pivot]
        unit, divisor = unit_normalizer(base[pivot], modulus)
        base[pivot:] = [entry * unit % modulus for entry in base[pivot:]]
        while True:
            for row in work[pivot + 1:]:
                value = row[pivot]
                if not value:
                    continue
                if value % divisor:
                    common, first, second = extended_gcd(divisor, value)
                    left, right = divisor // common, value // common
                    for idx in range(pivot, width):
                        top, bottom = base[idx], row[idx]
                        base[idx] = (first * top + second * bottom) % modulus
                        row[idx] = (left * bottom - right * top) % modulus
                    divisor = common
                else:
                    multiple = value // divisor
                    row[pivot:] = [(entry - multiple * other) % modulus
                                   for entry, other in zip(row[pivot:], base[pivot:])]
            column = next((idx for idx in range(pivot + 1, width) if base[idx] % divisor), None)
            if column is not None:
                value = base[column]
                common, first, second = extended_gcd(divisor, value)
                left, right = divisor // common, value // common
                for row in work[pivot:]:
                    top, side = row[pivot], row[column]
                    row[pivot] = (first * top + second * side) % modulus
                    row[column] = (left * side - right * top) % modulus
                divisor = common
                continue
            base[pivot + 1:] = [0] * (width - pivot - 1)
            bad = (next((row for row in work[pivot + 1:] if any(entry % divisor for entry in row[pivot + 1:])), None)
                   if divisor > 1 else None)
            if bad is None:
                break
            base[pivot + 1:] = bad[pivot + 1:]
        need(base[pivot] == divisor and modulus % divisor == 0, 'Smith pivot not a divisor')
        output.append(divisor)
    need(len(output) == size and all(right % left == 0 for left, right in zip(output, output[1:])),
         'Smith invariant-factor chain')
    return output


@lru_cache(None)
def phi(value):
    return sum(gcd(unit,value)==1 for unit in range(1,value+1))


def exact(numerator, denominator, message):
    quotient, rem = divmod(numerator,denominator)
    need(not rem,message)
    return quotient


def det(rows):
    work = [row[:] for row in rows]
    scale, previous = 1, 1
    for row in work:
        common = gcd(*row)
        if not common:
            return 0
        if common != 1:
            scale *= common
            row[:] = [entry//common for entry in row]
    for idx in range(len(work)-1):
        pos = next((pos for pos in range(idx,len(work)) if work[pos][idx]), None)
        if pos is None:
            return 0
        if pos != idx:
            work[pos], work[idx] = work[idx], work[pos]
            scale = -scale
        pivot = work[idx][idx]
        tail = work[idx][idx+1:]
        for row in work[idx+1:]:
            factor = row[idx]
            row[idx+1:] = [exact(pivot*entry-factor*other,previous,'nonexact Bareiss division')
                           for entry,other in zip(row[idx+1:],tail)]
        previous = pivot
    return scale * work[-1][-1]


def brunault(level):
    if level <= 4:
        return 1
    dim = level//2+1
    def entry(first,second):
        rem = first*second%level
        return level**2+6*rem*(rem-level)
    matrix = [[entry(first,second) for second in range(dim)] for first in range(dim)]
    result = Fraction(abs(det(matrix))*gcd(2,level)**2*288,(6*level**2)**dim*2**dim*level)
    for divisor in range(2,level+1):
        if level%divisor:
            continue
        if divisor>=3:
            result *= divisor**(phi(divisor)//2)
        if phi(divisor) == divisor-1:
            result *= Fraction(divisor**2,divisor**2-1)
    need(result.denominator == 1 and result>0,'Brunault order not a positive integer')
    return int(result)


def orbit_keys(level):
    result = []
    for divisor in range(1,level+1):
        if level%divisor:
            continue
        degree = phi(level//divisor)//(2 if divisor<=2 and level//divisor>2 else 1)
        for top in range(1+divisor//2):
            if gcd(top,divisor)==1:
                result.append((divisor,top,degree))
    result.sort(key=lambda item: item[:2]!=(level,1))
    need(result[0] == (level,1,1) and len(result)==level//2+1,'cusp orbit enumeration')
    return result


def cusp_row(level, divisor, top, mutation):
    raw = []
    for index in range(1,level//2+1):
        rem = top*index%divisor
        raw.append((level//divisor)*(divisor**2+6*rem*(rem-divisor)))
    if level%2==0:
        single = Fraction(level//divisor,24)*(Fraction(gcd(divisor,level//2)**2,level//2)
                                               - Fraction(divisor**2,level))
        need(raw[-1] == (1 if mutation=='eta' else 2)*12*level*single,'wrong doubled eta singleton')
    if level==5:
        return [exact(11*raw[0]+raw[1],60,'nonintegral cusp order'),
                exact(-5*raw[0]+5*raw[1],60,'nonintegral cusp order')]
    modulus = level*(1 if mutation=='turn' else gcd(level,2))
    first, second, third = raw[:3]
    one, square = 3*first-3*second+third, -2*first+3*second-third
    values = [12*one,modulus*square,5*first-8*second+3*third]
    values.extend(value-one-(index**2%modulus)*square for index,value in enumerate(raw[3:],4))
    return [exact(value,12*level,'nonintegral cusp order') for value in values]


def row(level, mutation=''):
    if level<=4:
        small = (1,2,2,3)[level-1]
        return 1, [], small, small
    keys = orbit_keys(level)
    rows = [cusp_row(level,divisor,top,mutation) for divisor,top,_ in keys]
    need(all(sum(key[2]*entry for key,entry in zip(keys,col))==0 for col in zip(*rows)),
         'nonzero orbit-weighted degree')
    matrix = rows[1:]
    if mutation=='relation':
        matrix = [[2*line[0]]+line[1:] for line in matrix]
    order = abs(det(matrix))
    need(order==brunault(level),'order differs from independent Bernoulli determinant')
    factors = [value for value in smith_mod(matrix,order) if value>1]
    need(prod(factors)==order,'Smith product differs from order')
    return order, factors, sum(key[2] for key in keys), len(keys)


def record(level):
    order, factors, cusps, orbits = row(level)
    entries = (level, order, ','.join(map(str, factors)) or '1', cusps, orbits)
    return '\t'.join(map(str, entries))


def same(level, expected, computed):
    need(expected == computed, f'level {level}: table differs from integral presentation')


def controls():
    for level, change, reason in ((20, 'turn', 'nonintegral cusp order'),
                                 (56, 'eta', 'wrong doubled eta singleton'),
                                 (57, 'relation', 'order differs from independent Bernoulli determinant')):
        try:
            row(level, change)
        except ValueError as error:
            need(str(error) == reason, f'unexpected rejection of {change}: {error}')
        else:
            raise ValueError(f'accepted {change}')
        print(f'REJECT {change}: {reason}')
    actual = record(16)
    altered = actual.split('\t')
    need(altered[2] == '2,10', 'level 16 control target changed')
    altered[2] = '20'
    try:
        same(16, '\t'.join(altered), actual)
    except ValueError as error:
        need(str(error) == 'level 16: table differs from integral presentation', 'wrong error on changed factors')
    else:
        raise ValueError('accepted a cyclic group of the same order at level 16')
    print('REJECT same-order substitution at level 16')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--range', nargs=2, type=int, metavar=('FIRST', 'LAST'), default=(1, 200))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--emit', action='store_true', help='write recomputed TSV rows to standard output')
    mode.add_argument('--controls', action='store_true', help='check rejection of four deliberate errors')
    mode.add_argument('--table', type=Path, default=Path(__file__).with_name('cuspidal_N200.tsv'))
    options = parser.parse_args()
    first, last = options.range
    need(1 <= first <= last <= 200, 'range must be contained in 1..200')
    if options.controls:
        controls()
        return
    if options.emit:
        print(HEADER)
        for level in range(first, last + 1):
            print(record(level), flush=True)
        return
    lines = options.table.read_text(encoding='ascii').splitlines()
    need(len(lines) == 201 and lines[0] == HEADER, 'expected a header and all 200 levels')
    for level, line in enumerate(lines[1:], 1):
        fields = line.split('\t')
        need(len(fields) == 5 and fields[0] == str(level), f'malformed row {level}')
    for level in range(first, last + 1):
        same(level, lines[level], record(level))
    print(f'PASS levels {first}..{last}: all invariant factors, orders, cusp counts and orbit counts')


if __name__ == '__main__':
    main()
