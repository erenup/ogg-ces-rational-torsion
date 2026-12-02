"""Labelwise integral winding: the same congruence for the binary and cubic multipliers."""

from argparse import ArgumentParser
from math import gcd
from pathlib import Path
from runpy import run_path


HERE=Path(__file__).resolve().parent
BIN=run_path(str(HERE/'vertical.py'))
SF,need=BIN['SF'],BIN['need']
EXAMPLES=((80,[3,13],2),(85,[2],2),(133,[4],3),(195,[8,47],2))


def loops(curve):
    level=curve.level
    one=(1,0,0,1,0)
    turn=(0,-1,1,-1,-4)
    cross=(0,-1,1,0,-3)
    def compose(left,right):
        aa,ab,ac,ad,phase=left
        ba,bb,bc,bd,other=right
        return ((aa*ba+ab*bc)%level,(aa*bb+ab*bd)%level,(ac*ba+ad*bc)%level,(ac*bb+ad*bd)%level,(phase+other)%12)
    def inverse(entry):
        aa,ab,ac,ad,phase=entry
        return ad,-ab,-ac,aa,-phase
    rotate=[curve.lookup(last,-down-last) for down,last in curve.pairs]
    def turns(start,end):
        matrix=one
        for _ in range(3):
            if start==end:
                return matrix
            start=rotate[start]
            matrix=compose(matrix,turn)
        raise ValueError('two flags not on one face')
    root=curve.lookup(0,1)
    rootface=next((pos for pos,(start,_) in enumerate(curve.dual) if curve.oriented[pos] in (root,rotate[root],rotate[rotate[root]])),None)
    if rootface is None:
        rootface=next(pos for pos in range(len(curve.oriented)) if curve.reverse[curve.oriented[pos]] in (root,rotate[root],rotate[rotate[root]]))
        rootidx=curve.dual[rootface][1]
    else:
        rootidx=curve.dual[rootface][0]
    need(rootidx==curve.tree[0][0], 'triangle of identity is not tree root')
    anchor={rootidx:(root,one)}
    for child,parent,edge,sign in curve.tree[1:]:
        flag=curve.oriented[edge]
        if sign<0:
            flag=curve.reverse[flag]
        origin,base=anchor[parent]
        path=compose(compose(base,turns(origin,flag)),cross)
        dest=curve.reverse[flag]
        need(curve.lookup(path[2],path[3])==dest,'incorrect Schreier path')
        anchor[child]=dest,path
    result=[]
    for edge in curve.chords:
        flag=curve.oriented[edge]
        start,end=curve.dual[edge]
        origin,base=anchor[start]
        dest,terminal=anchor[end]
        matrix=base
        for step in (turns(origin,flag),cross,turns(curve.reverse[flag],dest),inverse(terminal)):
            matrix=compose(matrix,step)
        aa,ab,ac,ad,phase=matrix
        need(ac==0 and aa in curve.group and aa*ad%level==1,'loop not in true level group')
        result.append((aa,phase))
    return result


def evaluate(den,rows,characters,ell):
    modulus=4 if ell==2 else 3
    primary=1
    while den%(ell*primary)==0:
        primary*=ell
    ring=primary*modulus
    size=SF['LocalSpan'](ell,ring,len(rows[0])).order(rows)
    extra=SF['LocalSpan'](ell,ring,len(rows[0])+1)
    result={}
    for label,char in characters.items():
        colsize=extra.order(row+[den*value] for row,value in zip(rows,char,strict=True))
        need(colsize%size==0 and modulus%(colsize//size)==0,'winding residue order')
        result[label]=colsize//size
    return result


def check(level,gens,ell,plant=False,generic=False):
    curve=SF['Surface'](level,gens)
    if not curve.genus:
        print('genus zero; F = 0')
        return
    active=(level%2!=0 and level%9!=0 and all(len({unit%divisor for unit in curve.group})%3==0 for divisor in SF['prime_divisors'](level) if divisor!=3)
            and not any((unit**2+unit+1)%level==0 for unit in curve.group))
    if ell==3 and not active:
        print('rational cubic excess zero; F3 = 0')
        return
    section=SF['sections']
    orig=section.__globals__['trial']
    section.__globals__['trial']=BIN['trial'] if level in BIN['LEVELS'] else orig
    try:
        den,rows,prime=BIN['SOC']['direct'](curve,relative=True) if generic else section(curve)
    finally:
        section.__globals__['trial']=orig
    paths=loops(curve)
    if ell==2:
        _,order,_,eligible,relations,chars=BIN['labels'](level,curve.group,gens)
        characters={(weight,mask):[(3*weight*phase+(0 if plant else 2*chars[mask][unit]))%4 for unit,phase in paths]
                    for weight,mask in sorted(eligible)}
        reps={min(BIN['labelsum'](label,rel) for rel in relations) for label in eligible}
    else:
        order,reps,relations=3,{0,1,2},{0}
        characters={weight:[weight*phase%3 for _,phase in paths] for weight in reps}
    residues=evaluate(den,rows,characters,ell)
    zeros={label for label,val in residues.items() if val==1}
    if plant:
        need(zeros==relations,'forgetting the sign changes the winding kernel')
    need(relations<=zeros and len(reps)==order,'rational relation does not die on the geometric open')
    if not generic:
        need(zeros==relations,'eligible winding kernel differs from rational relations')
    if ell==2:
        for label,val in residues.items():
            power=(0,0)
            for index in range(1,5):
                power=BIN['labelsum'](power,label)
                if power in relations:
                    break
            need(index%val==0 and (generic or index==val),'winding changes the wrong multiple of a binary label')
    print('WINDING',level,gens,'ell',ell,'d',len(paths),'Hecke',prime,'den',den,'all eligible/relations',len(characters),len(relations),
          'label:order in geometric open Pic',[(label,residues[label]) for label in sorted(reps)],flush=True)
    if zeros-relations:
        print('POSITIVE geometric labels modulo stable',sorted(zeros & reps - relations),flush=True)
    BIN['seed'].cache_clear()


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--plant-sign',action='store_true')
    parser.add_argument('--quick',action='store_true')
    parser.add_argument('--level',type=int)
    parser.add_argument('--adjoin',type=int,nargs='*',default=[])
    parser.add_argument('--prime',type=int,choices=(2,3),default=2)
    args=parser.parse_args()
    if args.plant_sign:
        try:
            check(80,[3,13],2,True)
        except ValueError as error:
            need(str(error)=='forgetting the sign changes the winding kernel','wrong sign control refusal')
            print('REJECT',str(error))
            raise SystemExit(2)
        raise ValueError('ignored sign accepted')
    elif args.level is not None:
        need(args.level>0 and all(gcd(unit,args.level)==1 for unit in args.adjoin),'invalid level or generators')
        if args.level<=5:
            print('genus zero; F = 0')
        else:
            check(args.level,args.adjoin,args.prime,generic=True)
    else:
        for row in EXAMPLES:
            check(*row)
        if not args.quick:
            for level in BIN['LEVELS']:
                check(level,BIN['EXPECTED'][level][0],2)
