"""Exact integral Hecke bound and noncuspidal coset at N=54, p=3."""

from pathlib import Path
import runpy


BASE = runpy.run_path(str(Path(__file__).with_name('farey.py')))
need = BASE['need']
diagonal = BASE['diagonal']
transpose = BASE['transpose']
PRIME = 3


def apply(matrix,vector,modulus):
    return [sum(value*other for value,other in zip(row,vector))%modulus for row in matrix]


def image(columns,power):
    return BASE['log_image'](transpose(columns),PRIME,power) if columns else 0


def zero(value):
    return not any(value)


def order(vector,modulus):
    if zero(vector):
        return 1
    from math import gcd
    return modulus//gcd(modulus,*vector)


def operator(symbols,matrices):
    (columns,boundary),_ = symbols.operator(matrices)
    need(not any(map(any,boundary)),'operator leaves absolute homology')
    return transpose(columns)


def kernel_layers(matrix,power):
    width = len(matrix[0])
    need(power>0 and all(len(row)==width for row in matrix),'invalid layer matrix')
    modulus = PRIME**power
    rows = [[value%modulus for value in row] for row in matrix]
    layers = []
    for depth in range(power):
        pivots,dependent = {},[]
        def clear(row):
            for slot,basis in pivots.items():
                scale = row[slot]
                if scale:
                    row = [(value-scale*other)%modulus for value,other in zip(row,basis)]
            return row
        for row in rows:
            reduced = clear(row)
            pivot = next((slot for slot,value in enumerate(reduced) if value%PRIME),None)
            if pivot is None:
                dependent.append(reduced)
            else:
                scale = pow(reduced[pivot],-1,modulus)
                pivots[pivot] = [value*scale%modulus for value in reduced]
        keep = [slot for slot in range(width) if slot not in pivots]
        width = len(keep)
        layers.append(width)
        if not width:
            return layers+[0]*(power-depth-1)
        rows = []
        for row in dependent:
            reduced = clear(row)
            need(all(reduced[slot]==0 for slot in pivots) and all(value%PRIME==0 for value in reduced),
                 'residual row is not divisible after unit elimination')
            rows.append([reduced[slot]//PRIME for slot in keep])
        modulus //= PRIME
    return layers


def kernel(matrix,power,full):
    modulus = PRIME**power
    vals,_,transform = diagonal(matrix,PRIME,power,track=True)
    size = len(matrix[0])
    if full:
        need(len(vals)==size and max(vals)<power,'upper bound not saturated in exponent')
    vals.extend([power]*(size-len(vals)))
    result = [[value*PRIME**(power-valuation)%modulus for value in column]
              for valuation,column in zip(vals,transform) if valuation]
    need(all(zero(apply(matrix,column,modulus)) for column in result),'Smith kernel witness failed')
    need(image(result,power)==sum(vals),'kernel image index disagrees')
    return result,sorted(PRIME**value for value in vals if value)


