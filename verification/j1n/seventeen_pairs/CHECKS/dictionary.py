"""Compare two normalized functions on X_1(18) in identical local parameters."""

from csv import DictReader
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
SIEGEL = run_path(str(HERE / 'products.py'))
LOCAL = run_path(str(HERE / 'tate_units.py'))
need = SIEGEL['need']


class Element(tuple):
    def __new__(cls, values=0):
        if isinstance(values, (int, Fraction)):
            values = (values, 0, 0, 0, 0, 0)
        return super().__new__(cls, values)

    def __add__(self, other):
        return Element(a+b for a, b in zip(self, Element(other)))

    __radd__ = __add__

    def __neg__(self):
        return Element(-a for a in self)

    def __sub__(self, other):
        return self + (-Element(other))

    def __rsub__(self, other):
        return Element(other) + (-self)

    def __mul__(self, other):
        out = [0]*11
        for pos, coeff in enumerate(self):
            for idx, val in enumerate(Element(other)):
                out[pos+idx] += coeff*val
        for pos in range(10, 5, -1):
            out[pos-3] += out[pos]
            out[pos-6] -= out[pos]
        return Element(out[:6])

    __rmul__ = __mul__

    def subst(self, root):
        value = ZERO
        for coeff in reversed(self):
            value = value*root + coeff
        return value

    def __pow__(self, exponent):
        if exponent < 0:
            return inverse(self) ** -exponent
        total, base = ONE, self
        while exponent:
            if exponent % 2:
                total *= base
            exponent //= 2
            if exponent:
                base *= base
        return total

    def __truediv__(self, other):
        return self * inverse(Element(other))

    def __rtruediv__(self, other):
        return Element(other) * inverse(self)


ZERO, ONE, THETA = Element(0), Element(1), Element((0, 1, 0, 0, 0, 0))
ZETA = THETA**6
CONJ = [THETA**power for power in (5, 7, 11, 13, 17)]
LAMBDA = 1-ZETA
SHORT, SHORTB = -LAMBDA, ZETA**2-1
LONG, LONGB = 2*SHORT, 2*SHORTB
DELTA = SHORTB-SHORT
ROOTS = [ONE, ZETA, ZETA**2]
SHIFTS = [ZERO, Element(-3), Element(-2), LONG, LONGB, SHORT, SHORTB]
R3 = {LONG:2, LONGB:-2, SHORT:-1, SHORTB:1}
RATIO = {SHORT:1, LONGB:1, SHORTB:-1, LONG:-1}
VRATIO = {LONGB:1, LONG:-1}
KEYS = SIEGEL['OLD']['EXPECTED_CUSPS']
MODEL_POWERS = ((0,84,0,-12,40,26,-92,0,0,-14,46,0,-138,0,0,0,0,0,46),
          (84,0,0,0,28,20,-12,0,0,0,0,0,-120,60,0,0,-60,0,120))


@lru_cache(None)
def inverse(value):
    other = prod((value.subst(root) for root in CONJ), start=ONE)
    norm = value*other
    need(not any(norm[1:]) and norm[0] != 0, 'zero denominator or bad field')
    return Element(Fraction(coeff, norm[0]) for coeff in other)


def factor_at(value, factors):
    return factors.get(value, 0), prod(((value-key)**power for key, power in factors.items() if key != value), start=ONE)


def context(key):
    top, bottom = key
    if bottom in (0, 9):
        value = None if not bottom else Element(-2)
        label = ({1:0, 5:1, 7:2} if not bottom else {1:0, 2:2, 4:1})[top]
        return value, ROOTS[label]
    if bottom % 3:
        first = top == 0
        cycle = (1, 7, 5) if first else (2, 4, 8)
        return ZERO if first else Element(-3), (THETA**5)**(7**cycle.index(bottom))
    return {3:LONGB, 6:SHORTB, 12:SHORT, 15:LONG}[bottom], None


def chart(key):
    value, root = context(key)
    if value is None or value == Element(-2):
        finite = value is not None
        shifts = [(-1, ONE) if not finite else (1, ONE) if shift == value else (0, value-shift) for shift in SHIFTS]
        expansions = [(root, 2 if finite else 1, root*DELTA/(4 if finite else 1)),
                      (root*(ZETA**2 if finite else ONE), 1 if finite else 2, root*(ZETA**2 if finite else ONE)*DELTA/(-2 if finite else 1)),
                      (root*(ZETA if finite else ONE), 1, root*(ZETA if finite else ONE)*DELTA*(Fraction(1,2) if finite else -1))]
        def row(index, shift):
            lead, order, next_coeff = expansions[index]
            return (order, next_coeff) if lead == shift else (0, lead-shift)
    else:
        ord_r, leading = factor_at(value, R3)
        ord_ratio, ratio = factor_at(value, RATIO)
        ord_vratio, vratio = factor_at(value, VRATIO)
        if root is not None:
            need(ord_r == 0 and root**3 == leading, 'cubic cusp coordinate')
            degree, scale = 1, ONE
        else:
            degree = 3
            ord_second = ord_r+3*ord_ratio
            use_second = abs(ord_r) != 1
            sign = ord_second if use_second else ord_r
            need(abs(sign) == 1, 'not a parameter')
            scale = (leading*(ratio**3 if use_second else ONE))**(-sign)
            root = ONE / (ratio*scale**ord_ratio) if use_second else ONE
            need(root**3 == leading*scale**ord_r, 'local cubic leading term')
        shifts = [(degree, scale) if shift == value else (0, value-shift) for shift in SHIFTS]
        triples = [(ord_r, root), (ord_r+degree*ord_ratio, root*ratio*scale**ord_ratio),
                   (ord_r+degree*ord_vratio, root*vratio*scale**ord_vratio)]
        def row(index, shift):
            order, lead = triples[index]
            if shift == ZERO or order < 0:
                return order, lead
            return (0, -shift) if order > 0 else (0, lead-shift)
    result = shifts + [row(0,ZERO),row(1,ZERO)] + [row(idx, shift) for idx in range(2) for shift in ROOTS] + [row(2,ZERO)] + [row(2,shift) for shift in ROOTS]
    need(len(result) == 19 and all(leading != ZERO for _, leading in result), 'vanishing chart')
    return result


def integer_solve(matrix, target):
    size = len(matrix[0])
    work = [list(row) for row in matrix]
    change = [[int(row == col) for col in range(size)] for row in range(size)]
    values, pos = list(target), 0
    for col in range(len(work)):
        ix = next((idx for idx in range(pos,size) if work[col][idx]), None)
        if ix is None:
            need(values[col] == 0, 'inconsistent divisor')
            continue
        for row in work+change:
            row[pos],row[ix] = row[ix],row[pos]
        for idx in range(pos+1,size):
            while work[col][idx]:
                quot = work[col][pos]//work[col][idx]
                for row in work+change:
                    row[pos],row[idx] = row[idx],row[pos]-quot*row[idx]
        need(values[col] % work[col][pos] == 0, 'divisor outside unit lattice')
        weight = values[col]//work[col][pos]
        for idx in range(len(work)):
            values[idx] -= weight*work[idx][pos]
        if pos == 0:
            solution = [0]*size
        for idx in range(size):
            solution[idx] += weight*change[idx][pos]
        pos += 1
    need(not any(values) and [sum(a*b for a,b in zip(row,solution)) for row in matrix] == list(target), 'bad integer solution')
    return solution


def pairs(value):
    need(not any(value[idx] for idx in (1,2,4,5)), 'not in K')
    return Fraction(value[0]+value[3]), Fraction(value[3])


def vp(value, prime):
    if not value:
        return 10**5
    num, den = Fraction(value).as_integer_ratio()
    power = 0
    while num % prime == 0:
        num //= prime
        power += 1
    while den % prime == 0:
        den //= prime
        power -= 1
    return power


def wild_val(value):
    first, second = pairs(value)
    return min(2*vp(first+second,3), 1+2*vp(second,3))


def residue(value, prime):
    return tuple(val.numerator*pow(val.denominator,-1,prime) % prime for val in pairs(value))


def sig_k(value):
    first, second = pairs(value)
    norm = first**2-first*second+second**2
    twos, threes = vp(norm,2)//2, vp(norm,3)
    remaining = value/(Element(2)**twos*LAMBDA**threes)
    phase = next((idx for idx,root in enumerate(ROOTS) if remaining in (root,-root)),None)
    need(phase is not None, 'not a rational cusp S-unit')
    return twos%3, threes%3, phase


def supported(number):
    for factor in (2,3):
        while number and number % factor == 0:
            number //= factor
    return abs(number) == 1


def certified_s_unit(value):
    need(value != ZERO and all(supported(Fraction(entry).denominator) for entry in value), 'S-integrality')
    norm = value*prod((value.subst(root) for root in CONJ), start=ONE)
    need(not any(norm[1:]) and supported(Fraction(norm[0]).numerator), 'S-unit norm')


def character(value, place):
    prime, theta = place
    total = 0
    for entry in reversed(value):
        num, den = Fraction(entry).as_integer_ratio()
        total = (total*theta+num*pow(den,-1,prime)) % prime
    ans = pow(total,(prime-1)//3,prime)
    return [pow(theta,6*idx,prime) for idx in range(3)].index(ans)


@lru_cache(None)
def coordinates():
    basis = (Element(2),1-THETA**2,THETA,1+THETA**2,1+THETA**4)
    for elem in basis:
        certified_s_unit(elem)
    places, columns = [], []
    vectors = list(product(range(3),repeat=5))
    keys = [() for _ in vectors]
    for prime in range(19,5000,18):
        if any(prime % idx == 0 for idx in range(2,isqrt(prime)+1)):
            continue
        for theta in range(2,prime):
            if pow(theta,9,prime) != prime-1 or pow(theta,6,prime) == 1:
                continue
            col = [character(item,(prime,theta)) for item in basis]
            new = [key+(sum(a*b for a,b in zip(col,vec))%3,) for key,vec in zip(keys,vectors)]
            if len(set(new)) > len(set(keys)):
                places.append((prime,theta))
                columns.append(col)
                keys = new
            if len(set(keys)) == len(vectors):
                return tuple(places),dict(zip(keys,vectors))
    raise ValueError('residue characters did not separate basis')


def sig_cubic(value):
    certified_s_unit(value)
    places, lookup = coordinates()
    return lookup[tuple(character(value,place) for place in places)]


def cusp_comparison(charts,anchors,product_powers):
    print('separating primes and theta images for cubic S-units:',coordinates()[0])
    model_orders = {1:(0,84),2:(84,0),3:(56,84),6:(0,84),9:(-28,0),
                       12:(0,0),15:(56,0),0:(-336,-420)}
    for key, row in zip(KEYS,charts):
        top,bottom = key
        xcoord, root = context(key)
        cubic = bottom % 3 != 0
        signature = sig_cubic if cubic else sig_k
        nums, sigs, ram = [], [], []
        for vector in (*product_powers,*MODEL_POWERS):
            order = sum(power*item[0] for power,item in zip(vector,row))
            coeff = prod(((item[1]/anc)**(power%3) for item,anc,power in zip(row,anchors,vector)),start=ONE)
            nums.append(order)
            sigs.append(''.join(map(str,signature(coeff))))
            if xcoord in (None,Element(-2)):
                val, lead = (-1,ONE) if xcoord is None else (-2,Element(Fraction(-1,2)))
                ram.append(sig_k(coeff/lead**((order*pow(val,-1,3))%3)))
        expected = model_orders[1 if cubic and top==0 else 2 if cubic else bottom] if top in (0,1) else (0,0)
        need(tuple(nums[-2:]) == expected,'algebraic divisor entry')
        need(sigs[:2] == sigs[2:], 'raw classes differ despite cube witness')
        if ram:
            need(len(set(ram)) == 1 and ram[0] == ((1,0,0) if bottom==9 else (0,0,0)), 'cusp obstruction differs')
        print(f'{top},{bottom}:', ','.join(map(str,nums)), '/',' '.join(sigs),'/','split' if not ram else ''.join(map(str,ram[0])))
    for exps in product_powers:
        changed = exps[:]
        changed[0] += 1
        need(any(sum((a-b)*item[0] for a,b,item in zip(changed,exps,row)) for row in charts),'divisor mutation escaped')
    print('controls: changed divisor detected; 2 is not a cube in K; known norm and inverse non-norm distinguished')
    need(sig_k(Element(2)) == (1,0,0),'bad cube control')


def local_point(product_powers, anchors):
    value = ZETA**2
    _, rad = factor_at(value,R3)
    need(rad == (-19-99*ZETA)/98 and min(vp(part,2) for part in pairs(rad)) == -1, 'wrong closed point')
    root = -6+7*ZETA
    for _ in range(2):
        root -= (root**3-rad)/(3*root**2)
    precision = wild_val(root**3-rad)-wild_val(3*root**2)
    second = root*factor_at(value,RATIO)[1]
    third = root*factor_at(value,VRATIO)[1]
    factors = [value-shift for shift in SHIFTS] + [root,second] + [item-shift for item in (root,second) for shift in ROOTS] + [third] + [third-shift for shift in ROOTS]
    loss = max(wild_val(item)-wild_val(base) for item, base in zip(factors[7:], [root,second]+[root]*3+[second]*3+[third]*4))
    need(precision-loss >= 5, 'not enough relative precision')
    radicand = (value**2+6*value+12)*(value**2+3*value+3)**2/(value**3*(value+2)**2)
    uniformizer = radicand*LAMBDA**3
    need(wild_val(uniformizer) == 1, 'not Eisenstein')
    normset = LOCAL['norms'](residue(uniformizer,9))
    def test(exps):
        result = prod(((item/anchor)**(exponent%3) for item,anchor,exponent in zip(factors,anchors,exps)),start=ONE)
        key = residue(result/uniformizer**wild_val(result),9)
        return key, key in normset
    product_powers = tuple(a-b for a,b in zip(*product_powers))
    model_powers = tuple(a-b for a,b in zip(*MODEL_POWERS))
    quotient = tuple(a-b for a,b in zip(product_powers,model_powers))
    answers = test(product_powers),test(model_powers),test(quotient),test(tuple(-a for a in product_powers))
    need([entry[1] for entry in answers] == [False,False,True,False], 'distinct obstruction at interior point')
    print('x=zeta^2: product, model, quotient, inverse (unit pair mod 9, norm?):', answers)
    print('uniformizer f*lambda^3 mod 9:',residue(uniformizer,9),'#unit norms:',len(normset),'relative precision lower bound:',precision-loss)


def main():
    from sys import argv
    charts = [chart(key) for key in KEYS]
    anchors = [lead for _,lead in charts[KEYS.index((1,0))]]
    matrix = [[order for order,_ in row] for row in charts]
    with (HERE/'cusp_orders.tsv').open() as source:
        saved = list(DictReader(source,delimiter='\t'))
    need([item['cusp'] for item in saved] == [f'{a},{b}' for a,b in KEYS], 'cusp dictionary')
    product_powers = [integer_solve(matrix,[int(item['ord_w'+str(idx)]) for item in saved]) for idx in (1,2)]
    for name, exps in zip(('product1','product2'),product_powers):
        print(name,'algebraic unit exponents:',','.join(map(str,exps)))
    for first,second in zip(product_powers,MODEL_POWERS):
        diff = [sum((a-b)*c for a,b,c in zip(first,second,row)) for row in matrix]
        need(all(entry%3 == 0 for entry in diff),'divisor ratio not divisible by three')
        print('global cube root of product/model, normalized exponents:',','.join(map(str,integer_solve(matrix,[entry//3 for entry in diff]))))
    changed = [row[0] for row in matrix]
    changed[0] += 1
    try:
        integer_solve(matrix, changed)
    except ValueError:
        pass
    else:
        raise ValueError('corrupted cusp divisor accepted')
    local_point(product_powers,anchors)
    if '--point' not in argv:
        cusp_comparison(charts,anchors,product_powers)


if __name__ == '__main__':
    main()
