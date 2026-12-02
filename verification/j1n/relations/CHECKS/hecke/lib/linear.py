"""Primary Hecke kernels, with embedded cusp tests on the integral compact lattice."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
CUSP = run_path(str(HERE/'cusp_lattice.py'))
OPERATORS, need = CUSP['OPERATORS'], CUSP['need']
FAREY, CERT = OPERATORS['FAREY'], OPERATORS['CERT']
transpose = FAREY['transpose']
CASES = ((56,2),(57,3),(60,2),(60,3),(62,2),(63,3))


@lru_cache(None)
def surface(level):
    return OPERATORS['Surface'](level,(1,level-1))


@lru_cache(None)
def periods(level):
    curve = surface(level)
    split = next(prime for prime in range(level+1,100*level,level) if OPERATORS['prime'](prime))
    denom, paths = CERT['periods'](curve,split)
    return denom, [[0]+row for row in paths]


def primary_matrix(level, prime, power):
    denom, paths = periods(level)
    part, unit = 1, denom
    while not unit%prime:
        part *= prime
        unit //= prime
    mod = prime**power
    need(mod%part==0,'primary cusp denominator exceeds precision')
    scalar = (mod//part)*pow(unit,-1,mod)
    return [[scalar*entry%mod for entry in row] for row in paths]


def compose(left,right,modulus):
    columns = transpose(right)
    return [[sum(first*second for first,second in zip(row,col))%modulus for col in columns] for row in left]


def null(rows, prime, power, saturated=False):
    width = len(rows[0])
    exps, _, basis = FAREY['diagonal'](rows,prime,power,track=True)
    if saturated:
        need(len(exps)==width,'upper kernel not saturated at chosen precision')
    exps.extend([power]*(width-len(exps)))
    mod = prime**power
    columns = [[entry*prime**(power-val)%mod for entry in col] for col,val in zip(basis,exps) if val]
    need(not columns or not any(map(any,compose(rows,transpose(columns),mod))),'kernel vector not killed')
    need((FAREY['log_image'](transpose(columns),prime,power) if columns else 0)==sum(exps),'kernel span order')
    return columns, [prime**val for val in exps if val]


def image_order(matrix, prime, power):
    return prime**FAREY['log_image'](matrix,prime,power)


def quotient_basis(upper, lower, prime, power):
    modulus = prime**power
    ann,_ = null(transpose(lower),prime,power)
    syndromes = compose(ann,transpose(upper),modulus)
    exps,_,change = FAREY['diagonal'](syndromes,prime,power,track=True)
    reps = compose(change[:len(exps)],upper,modulus)
    sizes = [modulus//prime**val for val in exps]
    sig = transpose(compose(ann,transpose(reps),modulus))
    need([modulus//gcd(modulus,*row) for row in sig]==sizes,'incorrect order of quotient generators')
    return sizes,reps


@lru_cache(None)
def test_operator(level,prime):
    return OPERATORS['upper_operator'](surface(level),prime)


def analyze(level, prime, bound, mutation='', mode='summary'):
    curve = surface(level)
    modpower = 15 if prime==2 else 11
    modulus = prime**modpower
    raw = primary_matrix(level,prime,modpower)
    orbits,galois = curve.orbits(1)
    lower = OPERATORS['orbit_matrix'](raw,orbits)
    expected = CUSP['primary'](CUSP['row'](level)[1],prime)
    need(image_order(lower,prime,modpower)==prod(expected),'stable periods disagree with unit group')
    star = CERT['operator'](curve,[(-1,0,0,1,1),(1,0,0,1,-1)])
    stack = [] if mutation=='star' else star[:]
    tests = [test for test in range(2,bound+1) if level%test and OPERATORS['prime'](test)]
    for test in tests:
        stack.extend(test_operator(level,test))
    need(not any(map(any,compose(stack,lower,modulus))),'rational cusp period not killed by upper operators')
    if mutation=='precision': null(stack,prime,1,True)
    upper, factors = null(stack,prime,modpower,True)
    upper_size = prod(factors)
    need(not upper_size%prod(expected),'lower not contained in upper')
    if mutation=='star':
        need(not any(map(any,compose(star,transpose(upper),modulus))),'nonreal upper plane')
    if mode=='summary':
        print(f'{level};{prime} g={curve.genus} r={tests} C={expected} U={factors} index={upper_size//prod(expected)}',flush=True)
    if upper_size==prod(expected):
        need(factors==expected,'equal orders with incompatible group invariants')
        return 1
    total=image_order(raw,prime,modpower)
    differences=[[row[perm[idx]]-row[idx] for idx in range(len(perm))] for perm in galois for row in raw]
    moved=image_order(differences,prime,modpower) if mutation!='galois' else 1
    fixed=CUSP['exact'](total,moved,'nonintegral fixed subgroup order')
    inside=CUSP['exact'](total,image_order(compose(stack,raw,modulus),prime,modpower),'nonintegral Hecke intersection')
    need(fixed%prod(expected)==upper_size%inside==0,'inconsistent geometric intersection')
    if mode=='summary': print(f'  Cgeom={total} fixed={fixed} Cgeom_intersect_U={inside} U_over_geom={upper_size//inside}',flush=True)
    sizes,reps = quotient_basis(upper,lower,prime,modpower)
    need(prod(sizes)==upper_size//prod(expected),'quotient order')
    need(fixed==prod(expected),'fixed geometric periods exceed the stable group')
    ann,_ = null(transpose(raw),prime,modpower)
    if mutation=='plane': ann,_=null(transpose(lower),prime,modpower)
    sig = transpose(compose(ann,transpose(reps),modulus))
    elementary=[]
    for coeffs in product(range(prime),repeat=len(sizes)):
        if not any(coeffs): continue
        coord = [coeff*(size//prime) for coeff,size in zip(coeffs,sizes)]
        if any(sum(value*entry for value,entry in zip(coord,col))%modulus for col in zip(*sig)):
            elementary.append(tuple(coord))
    need(not elementary,'order-prime outside coset escapes the geometric test')
    if mode=='summary':
        print(f'  U/C={sizes} order-prime cosets tested={prime**len(sizes)-1} outside=0 nonrational cosets={prod(sizes)-1}',flush=True)
    if mode=='vectors':
        for idx,(size,rep) in enumerate(zip(sizes,reps),1):
            common=gcd(modulus,*rep)
            print(level,prime,idx,size,modulus//common,','.join(str(value//common) for value in rep),sep='\t')
    if mode=='cosets':
        for coord in product(*(range(size) for size in sizes)):
            if not any(coord): continue
            order=max(size//gcd(size,entry) for size,entry in zip(sizes,coord))
            last=tuple(entry*(order//prime)%size for entry,size in zip(coord,sizes))
            need(any(last) and all(entry*prime%size==0 for entry,size in zip(last,sizes)),'empty final coset')
            print(level,prime,','.join(map(str,coord)),order,','.join(map(str,last)),'geometric-nonfixed-multiple',sep='\t')
    return upper_size//prod(expected)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--case',nargs=2,type=int)
    parser.add_argument('--bound',type=int,default=43)
    parser.add_argument('--mode',choices=('summary','vectors','cosets'),default='summary')
    parser.add_argument('--controls',action='store_true')
    args=parser.parse_args()
    if args.controls:
        for mutation,reason in (('precision','upper kernel not saturated at chosen precision'),
                ('galois','fixed geometric periods exceed the stable group'),
                ('plane','order-prime outside coset escapes the geometric test')):
            try: analyze(62,2,19,mutation,'quiet')
            except ValueError as exc:
                need(str(exc)==reason,'unexpected mutation: '+str(exc));print('REJECT',mutation,':',reason)
            else: raise ValueError('accepted '+mutation)
    else:
        if args.mode=='vectors': print('N\tell\tgenerator\tquotient_order\tdenominator\tcompact_coordinates')
        if args.mode=='cosets': print('N\tell\tquotient_coordinates\torder_mod_stable\torder_ell_multiple\tdecision')
        for level,prime in ([tuple(args.case)] if args.case else CASES):
            analyze(level,prime,args.bound,mode=args.mode)
