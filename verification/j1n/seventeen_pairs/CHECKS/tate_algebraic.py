"""Evaluate the algebraic survivor at q=1-zeta using eta and binomial expansions."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
ROW = run_path(str(HERE / 'closed_point.py'))
MODEL, PLACES = ROW['MODEL'], ROW['PLACES']
one, root, lam, need = (ROW[key] for key in ('one', 'root', 'lam', 'need'))
short, long, beta, delta = (ROW[key] for key in ('short', 'long', 'beta', 'delta'))
key = PLACES['unit_key']


def val(value):
    return PLACES['val'](value, 3)


def reduce_unit_ring(value, modulus):
    return MODEL['Eis'](*(Fraction(PLACES['residual'](coeff, modulus)) for coeff in (value.real, value.omega)))


def eta_unit(exps, precision):
    modulus = 3**(precision // 2)
    need(precision % 2 == 0, 'precision must be even')
    out = one
    for divisor, exponent in exps.items():
        for deg in range(divisor, precision, divisor):
            factor = reduce_unit_ring((one - lam**deg)**exponent, modulus)
            out = reduce_unit_ring(out * factor, modulus)
    return out


def specialize(precision, terms):
    value = eta_unit(ROW['ETA_X'], precision) / lam
    first = eta_unit(ROW['ETA_S'], precision) / lam
    radicand = MODEL['fvalue'](value)
    independent = eta_unit(ROW['ETA_F'], precision)
    need(val(lam * radicand - independent) >= precision, 'eta/rational f disagreement')
    need(val(MODEL['fraction_values'](value)[0] - first) >= precision - 1, 'eta/rational s disagreement')
    inverse = one / (first - beta)
    need((val(value), val(first), val(inverse), val(delta)) == (-1, -1, 1, 1), 'wrong local chart')
    term, branch = one, one
    for idx in range(1, terms + 1):
        term = term * delta * inverse * (1 - 3 * (idx - 1)) / idx
        branch += term
    branch = reduce_unit_ring(branch, 3 ** (precision // 2))
    ratio = (first - ROW['alpha']) / (first - beta)
    root_precision = min(terms + 2, precision)
    need(val(branch**3 - ratio) >= root_precision + 2 and val(branch - one) == 2, 'wrong binomial branch')
    twist = (value - long.conjugate()) / (value - long)
    factors = (value - short.conjugate(), branch - one, branch - root, twist * branch - root**2)
    orders = tuple(val(factor) for factor in factors)
    relative = min(precision, *(root_precision - loss for loss in orders[1:]))
    need(relative >= 4, 'insufficient relative precision of survivor')
    product = one / lam**3
    for factor in factors:
        product *= factor
    need(val(radicand) == -1 and key(lam * radicand) == (1, 0), 'specialization is not the claimed field')
    exponent = val(product)
    unit = product / lam**exponent
    print('precision, terms, r precision, factor valuations, guaranteed relative precision:',
          precision, terms, root_precision, orders, relative)
    print('valuation G, normalized qf, normalized G/lambda^v, ratio to 4z:',
          exponent, key(lam * radicand), key(unit), key(unit / (4 * root)))
    print('raw G/lambda^v modulo 9:', tuple(PLACES['residual'](coeff, 9) for coeff in (unit.real, unit.omega)))
    return exponent, key(unit), key(unit / (4 * root))


def main():
    result = specialize(20, 14)
    need(result == specialize(24, 18), 'precision replay differs')
    trials, norms = PLACES['wild_determinants'](lam)
    print('enumerated unit norm determinants:', trials, 'sign-normalized image:', sorted(norms))
    print('algebraic value / 4z / quotient: ', result[1] in norms, key(4 * root) in norms, result[2] in norms)
    need(trials == 54 * 81**2 and len(norms) == 9 and key(one) in norms, 'incomplete determinant enumeration')
    need(result[1] not in norms and key(4 * root) not in norms and result[2] in norms, 'decisive-point mismatch')


if __name__ == '__main__':
    main()
