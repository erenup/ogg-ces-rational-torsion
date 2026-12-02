"""Complete stable cuspidal groups: Streng's lattice, Smith reduction and a Bernoulli determinant."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
OPERATORS = run_path(str(HERE / 'operators.py'))
need, smith = OPERATORS['need'], OPERATORS['smith_mod']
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


def bernoulli_order(level):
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
    need(result.denominator == 1 and result>0,'Bernoulli order not a positive integer')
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


def primary(factors, prime):
    powers = []
    for value in factors:
        power = 1
        while not value%prime:
            power *= prime
            value //= prime
        if power>1:
            powers.append(power)
    return powers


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
    need(order==bernoulli_order(level),'order differs from independent Bernoulli determinant')
    factors = [value for value in smith(matrix,order) if value>1]
    need(prod(factors)==order,'Smith product differs from order')
    return order, factors, sum(key[2] for key in keys), len(keys)
