"""Integral homology, rational Abel--Jacobi coordinates, and the two-prime bound."""

from math import gcd,prod
from pathlib import Path
import runpy


CORE = runpy.run_path(str(Path(__file__).with_name('torsion.py')))
BASE = CORE['BASE']
need = BASE['need']
transpose = BASE['transpose']
operator = CORE['operator']
image = CORE['image']
one = (1,0,0,1)


def matmul(left,right):
    cols = transpose(right)
    return [[sum(first*second for first,second in zip(row,col)) for col in cols] for row in left]


def divide(value,by):
    result,remainder = divmod(value,by)
    need(remainder==0,'nonexact fraction-free division')
    return result


def periods(symbols,prime):
    compact,paths = symbols.scalar_prime(prime)
    size = len(compact)
    work = [left+right for left,right in zip(compact,paths)]
    previous = 1
    for idx in range(size-1):
        pivot = next((pos for pos in range(idx,size) if work[pos][idx]),None)
        need(pivot is not None,'singular compact operator')
        work[idx],work[pivot] = work[pivot],work[idx]
        base = work[idx]
        value = base[idx]
        for row in work[idx+1:]:
            entry = row[idx]
            row[idx+1:] = [divide(value*left-entry*right,previous) for left,right in zip(row[idx+1:],base[idx+1:])]
            row[idx] = 0
        previous = value
    denominator = abs(work[-1][size-1])
    need(denominator!=0,'singular terminal pivot')
    outputs = []
    for idx in reversed(range(size)):
        row = work[idx]
        vector = [denominator*entry for entry in row[size:]]
        for coeff,solved in zip(reversed(row[idx+1:size]),outputs):
            if coeff:
                vector = [entry-coeff*other for entry,other in zip(vector,solved)]
        outputs.append([divide(entry,row[idx]) for entry in vector])
    matrix = list(reversed(outputs))
    need(matmul(compact,matrix)==[[denominator*entry for entry in row] for row in paths],'period lift multiplication failed')
    divisor = gcd(denominator,*(entry for row in matrix for entry in row))
    return denominator//divisor,[[entry//divisor for entry in row] for row in matrix]


def orbits(symbols,point_model=False,base=0):
    generators = [symbols.permutation(unit,point_model) for unit in BASE['units'](54)]
    need(all(sorted(perm)==list(range(60)) and perm[base]==base for perm in generators),'bad cusp action')
    left = set(range(60))-{base}
    result = []
    while left:
        current = {min(left)}
        while True:
            updated = current.union(*(set(perm[idx] for idx in current) for perm in generators))
            if updated==current:
                break
            current = updated
        need(current<=left,'cusp orbits overlap')
        left -= current
        result.append(sorted(current))
    need(len(result)==27,'wrong cusp orbit count')
    return result


def factor(value):
    result = []
    trial = 2
    while trial*trial<=value:
        power = 0
        while value%trial==0:
            value //= trial
            power += 1
        if power:
            result.append((trial,power))
        trial += 1
    if value>1:
        result.append((value,1))
    return result


def local(matrix,denominator,prime):
    scalar,power = denominator,0
    while scalar%prime==0:
        scalar //= prime
        power += 1
    modulus = prime**power
    inverse = pow(scalar,-1,modulus)
    return power,[[value*inverse%modulus for value in row] for row in matrix]


def invariant_factors(matrix,denominator):
    common = gcd(denominator,*(value for row in matrix for value in row))
    matrix = [[value//common for value in row] for row in matrix]
    denominator //= common
    primes = factor(denominator)
    need(prod(prime**power for prime,power in primes)==denominator,'incomplete trial factorization')
    primary = []
    for prime,power in primes:
        _,entries = local(matrix,denominator,prime)
        vals,_,_ = BASE['diagonal'](entries,prime,power)
        primary.append(sorted(prime**(power-val) for val in vals))
    width = max(map(len,primary))
    return [prod(row) for row in zip(*([1]*(width-len(parts))+parts for parts in primary))]


def hecke(symbols,prime,swap=False,invert=False):
    maps = [(*element,1) for element in BASE['heilbronn'](prime)]
    unit = pow(prime,-1,54) if invert else prime
    maps += [(unit,0,0,unit,-prime if swap else -1),(*one,-1 if swap else -prime)]
    return operator(symbols,maps)


def calculate(mutation=''):
    symbols = BASE['Symbols'](54)
    need((len(symbols.pairs),len(symbols.cusps),symbols.genus)==(972,60,52),'wrong source curve')
    denominator,raw = periods(symbols,109)
    alternate,second = periods(symbols,163)
    if mutation=='period':
        second[0][0] += 1
    need((denominator,raw)==(alternate,second),'the splitting primes give different exact periods')
    orbit_list = orbits(symbols,mutation=='point-model')
    rat_matrix = [[sum(row[point-1] for point in orbit) for orbit in orbit_list] for row in raw]
    factors = invariant_factors(rat_matrix,denominator)
    need(factors==[3,3,3,9,9,1102437,1529080119],'wrong full rational cusp group')
    power,cusp_matrix = local(raw,denominator,3)
    _,rat_local = local(rat_matrix,denominator,3)
    cusps,rational = transpose(cusp_matrix),transpose(rat_local)
    need(power==4 and image(rational,power)==13 and image(cusps,power)==36,'unexpected primary cusp orders')
    star = operator(symbols,[(-1,0,0,1,-1 if mutation=='star-sign' else 1),(*one,-1)])
    operators = {prime:hecke(symbols,prime,mutation=='diamond' and prime==5) for prime in (5,7,13,17,19,23)}
    for mapping in [star,*operators.values()]:
        need(all(not any(CORE['apply'](mapping,vec,3**power)) for vec in rational),
             'conjugation or Hecke/diamond convention fails on rational cusps')
    scores = []
    for swap,invert in ((False,False),(True,False),(False,True),(True,True)):
        counts = []
        for prime in (5,7,13):
            mapping = hecke(symbols,prime,swap,invert) if swap or invert else operators[prime]
            counts.append(sum(any(CORE['apply'](mapping,vec,3**power)) for vec in rational))
        scores.append(counts)
    need([not any(row) for row in scores]==[True,False,False,False],
         'cusp classes disagree with the derived row normalization')
    print('nonzero rational cusp orbit images at 5,7,13 (ordinary, swapped, inverse, swapped inverse):',scores)
    point_base = symbols.cusp_index[(0,1)]
    point_orbits = orbits(symbols,True,point_base)
    full_cusps = [[0]*len(raw)]+transpose(raw)
    point_classes = [[sum(full_cusps[idx][slot]-full_cusps[point_base][slot] for idx in orbit)
                      for slot in range(len(raw))] for orbit in point_orbits]
    mirror = []
    for prime in (5,7,13):
        pair = (operators[prime],hecke(symbols,prime,True))
        mirror.append([sum(any(CORE['apply'](mapping,col,denominator)) for col in columns)
                       for columns in (transpose(rat_matrix),point_classes) for mapping in pair])
    need(mirror==[[0,27,27,0]]*3,'full cusp-model mirror disagrees with Eichler-Shimura')
    print('full orbit classes not killed at 5,7,13 (mu ordinary/swapped, point ordinary/swapped):',mirror)
    precision = 7
    stack = star+operators[5]+operators[7]
    group7,orders = CORE['kernel'](stack,precision,True)
    need(orders==[3,3,3,3,9,9,27,27],'wrong two-prime bound')
    layers = CORE['kernel_layers'](stack,precision)
    logs = [sum(layers[:depth]) for depth in range(1,precision+1)]
    need(logs==[8,12,14,14,14,14,14] and all(sum(order>=3**depth for order in orders)==count
         for depth,count in enumerate(layers,1)),'upper bound disagrees with successive unit ranks')
    print('log3 kernel orders from successive unit ranks at precisions 1 through 7:',logs)
    other,_ = CORE['kernel'](star+sum((operators[prime] for prime in (13,17,19,23)),[]),precision,True)
    need(image(group7+other,precision)==image(group7,precision)==image(other,precision)==14,'alternate Hecke bound differs')
    group = [[divide(value,3**(precision-power)) for value in column] for column in group7]
    need(image(group+rational,power)==14,'rational cusps not contained in upper group')
    print('X1: oriented rows=972 cusps=60 genus=52 absolute_rank=104; splitting primes 109,163 agree over the rationals')
    print('rational cuspidal factors={} log3_order=13; geometric cuspidal log3_order=36'.format(factors))
    print('two-prime kernel factors={} log3_order=14; alternate kernels agree as embedded groups'.format(orders))
    return symbols,power,rational,cusps,group
