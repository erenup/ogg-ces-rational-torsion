from argparse import ArgumentParser
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path


PERIOD = run_path(str(Path(__file__).with_name('transfer_coh.py')))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def primary_part(number):
    value = 1
    while number % (3 * value) == 0:
        value *= 3
    return value


def directed(prime, other):
    return pow(prime, (other - 1) // primary_part(other - 1), other) != 1


def run(mutation):
    previous = (13,19,43)
    prime = next(prime for prime in range(44,20001) if primary_part(prime-1) == 3 and
                 all(prime % trial for trial in range(2,isqrt(prime)+1)) and all(directed(prime,other) and directed(other,prime) for other in previous))
    require(prime == 61, 'fourth prime selection')
    primes = (*previous, prime)
    axis = next(unit for unit in range(2, prime) if pow(unit,3,prime) == 1)
    generators = ((3,17,1,1),(1,1,6,1),(1,1,1,axis),tuple(p-1 for p in primes))
    signed = PERIOD['direct_group'](generators, primes)
    local = signed
    require(all(directed(first,other) for first in primes for other in primes if first != other), 'lost a directed order')
    require(len(signed) == 162 and all(pow(unit,18,p)==1 for row in signed for unit,p in zip(row,primes,strict=True)) and any(any(pow(unit,6,p)!=1 for unit,p in zip(row,primes,strict=True)) for row in signed), '3-Sylow order or exponent')
    image_orders = tuple(primary_part(len({row[slot] for row in signed})) for slot in range(4))
    require(image_orders == (3,9,3,3) and prod(image_orders) > 81, 'fourth row is a product of projections')
    degrees = []
    for removed in (3,2):
        projected = {row[:removed] for row in local}
        require(PERIOD['cube_label'](local, primes[:removed+1]) and PERIOD['cube_label'](projected, primes[:removed]), 'cubic tests on consecutive levels')
        kernel, remainder = divmod(len(local), len(projected))
        require(not remainder and kernel == 3, 'bad Sylow deletion kernel')
        degree, remainder = divmod(primes[removed]**2-1, 1 if mutation and removed==3 else kernel)
        require(not remainder and gcd(degree,3)==1, 'new forgetful map has degree divisible by three')
        degrees.append(degree)
        local = projected
    print(f'E: n={prod(primes)}, primes={primes}, pure axes 43:6, 61:{axis}; |S|=81, exp=9, projections={image_orders}; all twelve directed orders divisible by three.')
    print(f'E: successive forgetting degrees {degrees}; projected signed group at 247 has order {len(local)}. All three levels pass the rational cubic test.')
    PERIOD['run'](None)
    print('E: H1(Gamma,P_H)=0 by the 247 principal-divisor calculation and prime-to-three norms; no nontrivial binary excess. No signed-slot distribution used.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--mutate-degree', action='store_true')
    try:
        run(parser.parse_args().mutate_degree)
    except (ValueError, KeyError, OSError) as error:
        raise SystemExit(f'REFUSED: {error}') from error
