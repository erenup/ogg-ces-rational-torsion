"""Primary Hecke kernels, with embedded cusp tests on the integral compact lattice."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import gcd, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent


SYMBOLS = run_path(str(HERE / 'operators.py'))
need = SYMBOLS['need']


FAREY, CERT = SYMBOLS['FAREY'], SYMBOLS['CERT']
transpose = FAREY['transpose']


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
