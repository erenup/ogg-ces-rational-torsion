"""Full dyadic cusp periods; sparse vertical Eisenstein trials at exact divisors."""

from array import array
from functools import cache
from argparse import ArgumentParser
from itertools import combinations
from math import gcd, prod
from pathlib import Path
from runpy import run_path


SF=run_path(str(Path(__file__).with_name('principal.py')))
need,Surface,Packing=(SF[key] for key in ('need','Surface','Packing'))
LEVELS=(260,520,1105,3485)
SOC=run_path(str(Path(__file__).with_name('socle.py')))
EXPECTED={260:([7,9],48,73,24,15,2016,(59,36,23,23),(2,1)),
          520:([9,37],48,313,48,24,2822400,(138,82,56,56),(2,1)),
          1105:([4,7,9],192,489,32,14,477066240,(126,79,47,47),(4,1)),
          3485:([2,3],640,1497,32,14,59435277693237089280,(68,32,36,36),(4,2))}


def logs(prime):
    size=(prime-1)&-(prime-1)
    unit=next(value for value in range(2,prime) if pow(value,size,prime)==1 and pow(value,size//2,prime)!=1)
    odd=(prime-1)//size
    table={pow(unit,idx,prime):idx for idx in range(size)}
    return {value:table[pow(value,odd*pow(odd,-1,size),prime)] for value in range(1,prime)}


def generators(level,group):
    made=SF['generate'](level,(-1,))
    gens=[]
    for unit in sorted(group):
        if unit not in made:
            gens.append(unit)
            made=SF['generate'](level,(-1,*gens))
    need(set(made)==set(group),'generators do not give the prescribed subgroup')
    return gens


def key(level):
    primes=SF['prime_divisors'](level)
    tables={p:logs(p) for p in primes if p!=2}
    def admitted(value):
        bits={p:table[value%p] for p,table in tables.items()}
        if level in (260,520):
            return (bits[5]-bits[13])%2==0 and (level==260 or int(value%8 in (3,5))==bits[5]%2)
        if level==1105:
            return len({bit%2 for bit in bits.values()})==1
        need(level==3485,'unplanned CRT key')
        return (bits[17]-bits[41])%4==0
    return tuple(unit for unit in SF['units'](level) if admitted(unit))


def labelsum(left,right):
    return ((left[0]+right[0])%4,left[1]^right[1])


def labels(level,group,gens):
    basis=[level-1,*gens]
    allowed=set()
    chars={}
    for mask in range(1<<len(basis)):
        signs={1:0}
        queue=[1]
        consistent=True
        for unit in queue:
            for idx,gen in enumerate(basis):
                dest=unit*gen%level
                expected=signs[unit]^(mask>>idx&1)
                if dest not in signs:
                    signs[dest]=expected
                    queue.append(dest)
                consistent &= signs[dest]==expected
        if not consistent:
            continue
        need(len(signs)==len(group),'incomplete character')
        chars[mask]=signs
        for weight in range(4):
            if signs[level-1]==weight%2 and all(weight%2==0 and signs[unit]==weight//2 for unit in group if unit**2%level==level-1):
                allowed.add((weight,mask))
    cond=[p for p in SF['prime_divisors'](level) if p!=2]
    binary=2
    while level%(binary*2)==0:
        cond.append(binary)
        binary*=2
    relations={(0,0)}
    rows=[]
    for conductor in sorted(cond):
        folded=len({min(unit%conductor,-unit%conductor) for unit in group})
        def bit(unit):
            if conductor%2:
                terminal=pow(unit,folded,conductor)
                need(terminal in (1,conductor-1),'incorrect terminal sign')
                return terminal!=1
            if conductor==2:
                return (unit-1)//2%2
            terminal=pow(unit,folded,2*conductor)
            need(terminal in (1,conductor-1,conductor+1,2*conductor-1),'unexpected true dyadic residue')
            return terminal in (conductor+1,2*conductor-1)
        label=(folded%4,sum(int(bit(gen))<<idx for idx,gen in enumerate(basis)))
        rows.append((conductor,folded,label[1]))
        need(label in allowed,'ineligible rational unit relation')
        old=list(relations)
        for _ in range(3):
            old=[labelsum(item,label) for item in old]
            relations.update(old)
    cosets={min(labelsum(item,rel) for rel in relations) for item in allowed}
    doubles={min(labelsum(labelsum(item,item),rel) for rel in relations) for item in cosets}
    return rows,len(cosets),len(doubles),allowed,relations,chars


def glued(group,primes,fold):
    def value(unit,prime):
        return min(unit%prime,(-unit)%prime) if fold else unit%prime
    result=[]
    for left,right in combinations(primes,2):
        image={(value(unit,left),value(unit,right)) for unit in group}
        result.append(len({first for first,_ in image})*len({second for _,second in image})//len(image))
    return result


def quartic(group,data,override_degree=None):
    level,low=3485,697
    subgroup=tuple(sorted({unit%low for unit in group}))
    lowgens=generators(low,subgroup)
    lowrows,order,doubles,allowed,relations,chars=labels(low,subgroup,lowgens)
    rows,order_up,doubles_up,top_allowed,top_relations,_=data
    need((order,doubles,order_up,doubles_up)==(4,2,4,2) and (2,0) not in relations|top_relations,'missing quartic direction')
    weight,mask=min(item for item in allowed if item[0]%2)
    liftmask=sum(chars[mask][unit%low]<<idx for idx,unit in enumerate([level-1,*generators(level,group)]))
    need((weight,liftmask) in top_allowed and (2*weight%4,0) not in top_relations,'pullback not primitive')
    degree=(5**2-1)*len(subgroup)//len(group)
    need(degree*len(group)==24*len(subgroup),'nonintegral degree')
    if override_degree is not None:
        degree=override_degree
    need(degree%4==2,'norm does not leave just the double')
    print('QUARTIC lower',low,'H order',len(subgroup),'adjoin -1 to',lowgens,'rows',lowrows,'primitive (weight,mask)',(weight,mask),
          'pullback',(weight,liftmask),'upstairs rows',rows,'degree',degree,'norm of lift & double mod 4',degree%4,2*degree%4,flush=True)


@cache
def seed(level):
    square=[level*level+6*idx*(idx-level) for idx in range(level)]
    lin=[0]+[2*idx-level for idx in range(1,level)]
    buf=array('q')
    for idx in range(level):
        left=lin[idx]
        neg=square[idx]
        for pos,right in enumerate(lin):
            add=(-idx-pos)%level
            sub=(idx-pos)%level
            buf.append(3*left*right+2*square[pos]+3*right*lin[add]+square[add]-2*neg+3*left*lin[sub]-square[sub])
    return buf


def vertical(curve):
    level=curve.level
    slots={}
    reps=[]
    for val in range(1,level):
        if val not in slots:
            slots.update(dict.fromkeys({h*val%level for h in curve.group},len(reps)))
            reps.append(val)
    diamonds=[unit for unit in reps if gcd(unit,level)==1]
    moves=[[slots[val*unit%level] for val in reps] for unit in diamonds]
    pack=Packing(len(reps),1000*level**4*(len(curve.pairs)+1)**3)
    weights=[None]*len(curve.pairs)
    values=seed(level)
    buckets=[slots[idx] for idx in range(1,level)]
    for pos,(down,last) in enumerate(curve.pairs):
        if weights[pos] is not None:
            continue
        sums=[0]*len(reps)
        lhs,rhs=down,last
        for slot in buckets:
            sums[slot]+=values[lhs*level+rhs]
            lhs+=down
            rhs+=last
            if lhs>=level:
                lhs-=level
            if rhs>=level:
                rhs-=level
        for unit,perm in zip(diamonds,moves):
            weights[curve.lookup(unit*down,unit*last)]=pack.pack([sums[idx] for idx in perm])
    need(all(val==-weights[idx] for val,idx in zip(weights,curve.reverse)),'vertical reversal')
    return pack,curve.reduce([weights[pos] for pos in curve.oriented])


def transformed(source,target,rows,matrix):
    top,side,low,last=matrix
    seen={}
    def path(num,den):
        if not den:
            return ()
        num,den=SF['FAREY']['fraction'](num,den)
        key=(num,den)
        if key not in seen:
            older,old=(0,1),(1,0)
            ids=[]
            while den:
                step,remain=divmod(num,den)
                new=(step*old[0]+older[0],step*old[1]+older[1])
                sign=new[0]*old[1]-old[0]*new[1]
                ids.append(target.edge_id[target.lookup(new[1],sign*old[1])])
                older,old=old,new
                num,den=den,remain
            seen[key]=tuple(ids)
        return seen[key]
    edges=[0]*len(target.oriented)
    for value,edge in zip(rows,source.chords,strict=True):
        upper,bottom=SF['FAREY']['BASE']['representative_with_bottom_row'](source.pairs[source.oriented[edge]],source.level)
        for sign,num,den in zip((1,-1),upper,bottom,strict=True):
            for signed in path(top*num+side*den,low*num+last*den):
                if signed:
                    edges[abs(signed)-1]+=value*(sign if signed>0 else -sign)
    return target.reduce(edges)


def trial(curve):
    level=curve.level
    charts={}
    matrices=[]
    wanted=len(curve.cusps)-1
    for divisor in [v for v in range(1,level+1) if level%v==0 and gcd(v,level//v)==1]:
        comp=level//divisor
        units=tuple(sorted((unit if divisor==1 else pow(unit,-1,divisor)+divisor*((unit-pow(unit,-1,divisor))*pow(divisor,-1,comp)%comp) if comp!=1 else pow(unit,-1,level)) for unit in curve.group))
        if units not in charts:
            source=curve if units==curve.group else Surface(level,generators(level,units))
            charts[units]=(source,*vertical(source))
        src,pack,data=charts[units]
        if divisor==1:
            rows=data
        else:
            coef=pow(divisor,-1,comp) if comp>1 else 0
            matrix=(divisor*coef,(divisor*coef-1)//comp,level,divisor)
            need(matrix[0]*matrix[3]-matrix[1]*matrix[2]==divisor,'incorrect Atkin determinant')
            rows=transformed(src,curve,data,matrix)
        bdy=[pack.unpack(val) for val in curve.boundary(rows)[1:]]
        matrices.append((pack,rows,bdy))
        boundary=[sum((entry[2][idx] for entry in matrices),[]) for idx in range(wanted)]
        try:
            chosen=SF['independent'](boundary)
        except ValueError as error:
            need(str(error)=='trial cusp boundaries have not certified full rank','unexpected rank error')
            continue
        need(len(chosen)==wanted,'missing boundary rank')
        print('vertical chart divisors through',divisor,'basis width',wanted,flush=True)
        packedrows=[[pack.unpack(val) for val in rows] for pack,rows,bdy in matrices]
        chains=[[line[idx] for idx in chosen] for line in (sum(lines,[]) for lines in zip(*packedrows,strict=True))]
        return chains,[[line[idx] for idx in chosen] for line in boundary]
    raise ValueError('vertical exact-divisor trials do not span at '+str(level))


def row(level):
    group=key(level)
    gens=generators(level,group)
    curve=Surface(level,gens)
    labeldata=labels(level,group,gens)
    rows_label,order,doubles=labeldata[:3]
    expected=EXPECTED[level]
    need((gens,len(group),curve.genus,len(curve.cusps))==expected[:4] and (order,doubles)==expected[-1], 'wrong CRT row or rational candidate group')
    print('KEY',level,'adjoin -1 to',gens,'|H|',len(group),'genus',curve.genus,'cusps',len(curve.cusps),'binary rows (conductor,folded,bits)',rows_label,'|E2|,|2E2|',order,doubles,flush=True)
    if level in (1105,3485):
        primes=SF['prime_divisors'](level)
        paired=[glued(group,primes,fold) for fold in (False,True)]
        need(paired==([[2,2,2]]*2 if level==1105 else [[1,1,4]]*2),'wrong pairwise gluing')
        print('pairwise common quotients, unsigned then folded:',paired,flush=True)
    if level==3485:
        quartic(group,labeldata)
    section=SF['sections']
    default_trial=section.__globals__['trial']
    section.__globals__['trial']=trial
    try:
        denominator,rows,prime=section(curve)
    finally:
        section.__globals__['trial']=default_trial
    if level==260:
        other,alt,test=section(curve)
        need((other,test)==(denominator,prime) and alt==rows,'full-characteristics section differs')
        print('260 reference section: full-characteristic and vertical algorithms agree on every integral numerator',flush=True)
    perms=curve.permutations()
    num,tests,witness=SF['compare'](denominator,rows,perms,2)
    need(len(tests)==1 and tests[0][0]==2,'no dyadic certificate')
    _,geom,moved,stable,index=tests[0]
    stats=tuple(v.bit_length()-1 for v in (geom,moved,geom//moved,stable))
    print('PERIOD',level,'K=Q','Galois orbits',num,'Hecke',prime,'den',denominator,'log2 geom,delta,fixed,stable',stats,'fixed/stable',index,flush=True)
    for div in witness:
        print('POSITIVE DIVISOR',level,[(c,v) for c,v in zip(curve.cusps,div,strict=True) if v],flush=True)
    need(geom==moved*stable*index and (not witness)==(index==1),'geometric order identity')
    storder,full,extra=SOC['evaluate'](denominator,rows,perms)
    if extra is not None:
        print('POSITIVE SOCLE DIVISOR',level,[(c,v) for c,v in zip(curve.cusps,extra,strict=True) if v],flush=True)
    need(storder==stable and (full==storder)==(index==1),'socle and full index disagree')
    print('SOCLE',level,'modulus',denominator & -denominator,'log2(C),log2(W),|F[2]|',storder.bit_length()-1,full.bit_length()-1,full//storder,flush=True)
    need((num,denominator,stats)==expected[4:7] and prime==7 and index==1 and full==storder,'named period certificate changed')
    seed.cache_clear()


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('levels',type=int,nargs='*')
    parser.add_argument('--controls',action='store_true')
    args=parser.parse_args()
    need(list(seed(11))==SF['polynomial_seed'](11),'expanded seed differs')
    if args.controls:
        SOC['controls']()
        grp=key(3485)
        try:
            quartic(grp,labels(3485,grp,generators(3485,grp)),4)
        except ValueError as error:
            need(str(error)=='norm does not leave just the double','wrong norm control refusal')
            print('REJECT',str(error))
        else:
            raise ValueError('accepted incorrect quartic norm')
        pos=SF['Surface'](33,[2])
        den,mat,probe=SOC['direct'](pos)
        den2,other,probe2=SF['sections'](pos)
        left,right=(SF['compare'](denom,matrix,pos.permutations(),2)[1] for denom,matrix in ((den,mat),(den2,other)))
        need(left==right and den==den2==60 and probe!=probe2 and SOC['evaluate'](den,mat,pos.permutations())==(2,2,None),'direct/section disagree at 33')
        print('direct compact and relative section agree at 33; split and auxiliary primes',probe,probe2)
    else:
        for level in args.levels or LEVELS:
            need(level in LEVELS,'not one of the predeclared targets')
            row(level)
