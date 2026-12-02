"""The two degeneracy parameters and their units on the cubic model."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


def need(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Eis:
    real: Fraction = Fraction(0)
    omega: Fraction = Fraction(0)

    def __add__(self, other):
        other = as_eis(other)
        return Eis(self.real + other.real, self.omega + other.omega)

    __radd__ = __add__

    def __neg__(self):
        return Eis(-self.real, -self.omega)

    def __sub__(self, other):
        return self + (-as_eis(other))

    def __rsub__(self, other):
        return as_eis(other) - self

    def __mul__(self, other):
        other = as_eis(other)
        cross = self.omega * other.omega
        return Eis(self.real * other.real - cross,
                   self.real * other.omega + self.omega * other.real - cross)

    __rmul__ = __mul__

    def conjugate(self):
        return Eis(self.real - self.omega, -self.omega)

    def inverse(self):
        norm = (self * self.conjugate()).real
        need(norm != 0, 'division by zero')
        return self.conjugate() * (1 / Fraction(norm))

    def __truediv__(self, other):
        return self * as_eis(other).inverse()

    def __rtruediv__(self, other):
        return as_eis(other) * self.inverse()

    def __pow__(self, exponent):
        if exponent < 0:
            return self.inverse() ** (-exponent)
        result, factor = ONE, self
        while exponent:
            if exponent % 2:
                result *= factor
            exponent //= 2
            factor *= factor
        return result

    def __str__(self):
        return f'({self.real},{self.omega})'


def as_eis(value):
    return value if isinstance(value, Eis) else Eis(Fraction(value))


ONE, ROOT = Eis(Fraction(1)), Eis(Fraction(0), Fraction(1))
ROOTS = [ONE, ROOT, ROOT**2]
SHORT = ROOT - 1
LONG = 2 * SHORT
ALPHA, BETA = 3 * SHORT, 3 * SHORT.conjugate()
DIFF = (BETA - ALPHA) / 3
XVAL = [None, as_eis(0), as_eis(-3), LONG.conjugate(), SHORT.conjugate(), as_eis(-2),
        SHORT, LONG, as_eis(-2), as_eis(-2), None, None]
BRANCH = {0: 0, 5: 0, 8: 2, 9: 1, 10: 1, 11: 2}
LENGTH = [1, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]
SHIFTS = [as_eis(0), as_eis(-3), as_eis(-2), LONG, LONG.conjugate(), SHORT, SHORT.conjugate()]
NAMES = ['x', 'x+3', 'x+2', 'x-M', 'x-Mbar', 'x-L', 'x-Lbar', 'r', 'R',
         'r-1', 'r-z', 'r-z2', 'R-1', 'R-z', 'R-z2', 'v', 'v-1', 'v-z', 'v-z2']


def fraction_values(value):
    first = value ** 2 * (value + 3) / (value + 2) ** 2
    second = value * (value + 3) ** 2 / (value + 2)
    return first, second


def factor_r(value):
    return (value - SHORT) * (value - LONG.conjugate()) / ((value - SHORT.conjugate()) * (value - LONG))


def fvalue(value):
    return ((value**2 + 6 * value + 12) * (value**2 + 3 * value + 3)**2 /
            (value**3 * (value + 2)**2))


def columns():
    result = []
    for root in SHIFTS:
        result.append([(-1 if value is None else (3 if index in (3, 4, 6, 7) else 1) if value == root else 0)
                       for index, value in enumerate(XVAL)])
    for second in (False, True):
        rdiv = [0] * 12
        for index, (first, other) in {3: (-2, 1), 4: (1, -2), 6: (-1, 2), 7: (2, -1)}.items():
            rdiv[index] = other if second else first
        result.append(rdiv)
    for second in (False, True):
        for index in range(3):
            div = [min(0, value) for value in result[7 + int(second)]]
            for slot, label in BRANCH.items():
                infinity = XVAL[slot] is None
                residue = (label + (2 if second and not infinity else 0)) % 3
                if residue == index:
                    div[slot] = 1 + int(second == infinity)
            result.append(div)
    vdiv = [int(idx in (3, 4)) - int(idx in (6, 7)) for idx in range(12)]
    result.append(vdiv)
    for index in range(3):
        div = [min(0, value) for value in vdiv]
        for slot, label in BRANCH.items():
            if (label + int(XVAL[slot] is not None)) % 3 == index:
                div[slot] = 1
        result.append(div)
    need(all(sum(coeff * size for coeff, size in zip(col, LENGTH)) == 0 for col in result), 'unit degree')
    return result


def solve(matrix, rhs):
    work = [list(map(Fraction, row)) + [Fraction(value)] for row, value in zip(matrix, rhs)]
    dimension = len(work[0]) - 1
    for index in range(dimension):
        pivot = next((pos for pos in range(index, len(work)) if work[pos][index]), None)
        if pivot is None:
            return None
        work[index], work[pivot] = work[pivot], work[index]
        factor = work[index][index]
        work[index] = [value / factor for value in work[index]]
        for pos, row in enumerate(work):
            if pos != index:
                factor = row[index]
                work[pos] = [value - factor * entry for value, entry in zip(row, work[index])]
    if any(any(row) for row in work[dimension:]):
        return None
    return [row[-1] for row in work[:dimension]]


def check_product(exps, target):
    actual = [sum(power * value for power, value in zip(exps, row)) for row in zip(*columns())]
    need(actual == target, 'wrong principal divisor')


def find_product(target):
    basis = columns()
    best = None
    for extra in combinations(range(7, len(basis)), 4):
        selected = [*range(7), *extra]
        sol = solve(zip(*(basis[idx] for idx in selected)), target)
        if sol is None or any(value.denominator != 1 for value in sol):
            continue
        cand = [0] * len(basis)
        for idx, value in zip(selected, sol):
            cand[idx] = int(value)
        if best is None or sum(map(abs, cand)) < sum(map(abs, best)):
            best = cand
    return best


def at_branch(slot):
    inf = XVAL[slot] is None
    values = [(1, ONE) if not inf and root == -2 * ONE else
              ((-1, ONE) if inf else (0, XVAL[slot] - root)) for root in SHIFTS]
    rdata = []
    for second in (False, True):
        power = (BRANCH[slot] + (2 if second and not inf else 0)) % 3
        residue = ROOTS[power]
        order = 1 + int(second == inf)
        denom = ONE if inf else as_eis(-2 if second else 4)
        lead = residue * DIFF / denom
        rdata.append((residue, order, lead))
        values.append((0, residue))
    for residue, order, lead in rdata:
        values.extend((order, lead) if residue == root else (0, residue - root) for root in ROOTS)
    residue = ROOTS[(BRANCH[slot] + int(not inf)) % 3]
    lead = residue * (-DIFF if inf else DIFF / 2)
    values.append((0, residue))
    values.extend((1, lead) if residue == root else (0, residue - root) for root in ROOTS)
    val_f = (-1, ONE) if inf else (-2, as_eis(Fraction(-1, 2)))
    return val_f, values


def normed_values(slot):
    radicand, values = at_branch(slot)
    scales = at_branch(0)[1]
    return radicand, [(order, lead / scale) for (order, lead), (_, scale) in zip(values, scales)]


def signature(value):
    need(value != as_eis(0), 'zero has no cube class')
    scale = ONE
    norm = (value * value.conjugate()).real
    for prime, generator, weight in ((2, as_eis(2), 2), (3, ONE - ROOT, 1)):
        num, den = norm.numerator, norm.denominator
        exponent = 0
        while num % prime == 0:
            num //= prime
            exponent += 1
        while den % prime == 0:
            den //= prime
            exponent -= 1
        need(exponent % weight == 0, 'unexpected S-unit valuation')
        scale *= generator ** (exponent // weight)
    unity = value / scale
    idx = next((idx for idx, root in enumerate(ROOTS) if unity in (root, -root)), None)
    need(idx is not None, 'outside the S-unit group')
    def valuation(prime):
        numer, denom = norm.numerator, norm.denominator
        value = 0
        while numer % prime == 0:
            value += 1
            numer //= prime
        while denom % prime == 0:
            value -= 1
            denom //= prime
        return value
    return valuation(2) // 2 % 3, valuation(3) % 3, idx


def branch_test(slot, exps):
    (order_f, lead_f), values = normed_values(slot)
    order = sum(power * item[0] for power, item in zip(exps, values))
    lead = ONE
    for power, (_, coeff) in zip(exps, values):
        lead *= coeff ** power
    return branch_signature(order_f, lead_f, order, lead)


def branch_signature(order_f, lead_f, order, lead):
    need(order_f % 3 != 0, 'not a ramified horizontal point')
    index = order * pow(order_f % 3, -1, 3) % 3
    return signature(lead / lead_f ** index)
