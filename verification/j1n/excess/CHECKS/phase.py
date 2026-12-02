"""Shared criterion: least binary obstruction to scalar augmentation, both primary tests, and free-prime transport."""

from argparse import ArgumentParser
from csv import DictReader
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
BIN = run_path(str(HERE/'vertical.py'))
SF, SOC, need = BIN['SF'], BIN['SOC'], BIN['need']


def subgroup_data(level, gens):
    group = SF['generate'](level, [-1,*gens])
    return group, BIN['labels'](level, group, gens)


def free_case(level, gens, prime):
    group, (_, order, doubles, candidates, relations, chars) = subgroup_data(level, gens)
    top = level*prime
    block = set(group)
    enlarged = tuple(unit for unit in SF['units'](top) if unit%level in block)
    topgens = BIN['generators'](top, enlarged)
    _, size, twice, allowed, newrels, _ = BIN['labels'](top, enlarged, topgens)
    need(len(enlarged) == (prime-1)*len(group), 'not a free prime axis')
    def representative(pair, rels):
        return min(BIN['labelsum'](pair, rel) for rel in rels)
    cosets = {}
    for weight, mask in candidates:
        source = representative((weight, mask), relations)
        upper = (weight, sum(chars[mask][unit%level] << idx for idx,unit in enumerate([top-1,*topgens])))
        need(upper in allowed, 'pullback fails elliptic test')
        image = representative(upper, newrels)
        need(cosets.setdefault(source, image) == image, 'pullback ambiguous on relations')
    need(len(cosets) == len(set(cosets.values())) == order == size and doubles == twice, 'free-prime pullback not isomorphic')
    return bool([unit for unit in group if unit*unit%level == level-1])


def binary_examples(plant):
    survey = list(DictReader((HERE/'data/survey.tsv').open(), delimiter='\t'))
    need({row['E'] for row in survey} == {'-','2','3'} and {int(row['N']) for row in survey}==set(range(1,401)), 'incomplete survey or unexamined binary type')
    need(len(survey) == 4446 and min(int(row['N']) for row in survey if row['E']=='2') == 80, 'wrong least binary survey level')
    need(min(int(row['N']) for row in survey if int(row['N'])%2 and row['E']=='2' and any(tag.startswith('0:') for tag in row['classes_w:chi:proper'].split(';')[1:])) == 195, 'wrong first odd pure-sign row')
    grp, info = subgroup_data(80,[3,13])
    control, extra = subgroup_data(80,[3])
    got = (info[1],extra[1])
    reduced = {unit%10 for unit in grp}
    need(reduced == {unit%10 for unit in control} == set(SF['units'](10)) and got==(2,1), 'bad same-radical pair')
    for level, gens in ((80,[3,13]),(195,[8,47])):
        _, (rows, order, _, eligible, relations, _) = subgroup_data(level,gens)
        need(order == 2 and (0,2) in eligible-relations and (0,0) in relations, 'missing pure-sign label')
        print('binary',level,'on [-1,*gens]',gens,'same weight:',(0,0),'trivial;', (0,2),'nontrivial; relations',rows)
        if plant=='weight':
            need((0,2) in relations,'scalar augmentation identified unequal labels')
    print('80 and its control: same true H modulo rad(80)=10, E2 orders',got)
    need((2+1)%2 == 1 and (5**2-1)%2 == 0 and 9*5%12 == 9, 'wrong literal augmentation test')
    print('literal dyadic slot at p=2: empty-support relation has augmentation 1 mod 2; not well defined')
    print('p=5: signed vertical h norm is two unsigned slots, raw weight 0; binary T^5 phase zeta12^9 has order 4')


def controls():
    try:
        binary_examples('weight')
    except ValueError as error:
        need(str(error)=='scalar augmentation identified unequal labels','unintended phase control refusal')
        print('REJECT',str(error))
    else:
        raise ValueError('accepted scalar sign substitution')
    ans = SOC['evaluate'](9,[[1,1,1]],[[0,2,3,1]],prime=3)
    need(ans[:2] == (3,9) and ans[2] is not None,'missed cubic divisor requiring an order-nine lift')
    print('POSITIVE cubic control: C,W',ans[:2],'divisor',ans[2])


def run():
    binary_examples(None)
    for level,gens,ell,stable in ((80,[3,13],2,512),(85,[2],2,2048),(133,[4],3,27),(195,[8,47],2,274877906944)):
        surface = SF['Surface'](level,gens)
        den,periods,probe = SF['sections'](surface)
        perms = surface.permutations()
        actual = SOC['evaluate'](den,periods,perms,prime=ell)
        total = SF['compare'](den,periods,perms,ell)[1]
        need(len(total)==1 and total[0][0]==ell and total[0][3:]==(stable,1) and actual==(stable,stable,None), 'shared finite criterion discrepancy')
        print('COMMON',level,gens,'ell',ell,'T',probe,'den',den,'C,W,|F[ell]|',*actual[:2],actual[1]//actual[0],flush=True)
    cases=[(7,[]),(12,[5]),(13,[5]),(15,[2]),(16,[3]),(17,[4]),(33,[2]),(65,[57]),(80,[3,13]),(85,[2]),(195,[8,47]),(697,[2,3])]
    flags=[free_case(level,gens,prime) for level,gens in cases for prime in (5,13,17) if gcd(level,prime)==1]
    need(all(index in flags for index in (True,False)), 'elliptic branch not exercised')
    print('free 1-mod-4 prime: all label classes transport bijectively;',len(flags),'pairs, with elliptic roots',sum(flags),'without',len(flags)-sum(flags))


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--controls',action='store_true')
    args=parser.parse_args()
    controls() if args.controls else run()
