"""Recompute the indicated bound, identity, or deliberately altered input."""

from pathlib import Path
from runpy import run_path
from sys import argv


HERE = Path(__file__).resolve().parent


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def module(name):
    return run_path(str(HERE / (name + '.py')))


def printed():
    table = {}
    for line in (HERE.parent / 'STATEMENT.md').read_text(encoding='utf-8').splitlines():
        fields = [field.strip() for field in line.strip('|').split('|')]
        if line.startswith('| ') and fields[0].isdigit():
            require(len(fields) == 4, 'malformed theorem row')
            pair = tuple(map(int, fields[:2]))
            require(pair not in table, 'duplicate theorem row')
            table[pair] = (int(fields[2]), fields[3])
    return table


def compare_row(reference, computed):
    pair = tuple(computed[:2])
    require(reference[pair] == (computed[2], computed[5]), 'printed invariant factors or genus disagree')
    require(computed[6] == computed[7], 'stable divisor classes do not exhaust fixed geometric cusps')
    require(computed[-2] == computed[6] * (9 if pair in ((3,18),(3,21)) else 1), 'unexpected residual index bound')


def bounds():
    method = module('rows')
    table = printed()
    require(set(table) == set(method['CASES']) and len(table) == 17, 'incorrect theorem domain')
    print('M N genus single/orbits/cusps split-primes stable-factors C fixed-A split-kernel intersection split-count-gcd split-bound conjugate-primes combined-kernel combined-bound socle-ratios socle-bound local-cuts final-bound comparison')
    for pair in sorted(table):
        result = method['native'](*pair)
        compare_row(table, result)
        print(*result, flush=True)
    method['controls']()


def prime_to_three():
    method = module('rows')
    curve, orbits, generators = method['field_and_surface'](3,18)
    *_, factors, _, fixed = method['cusp_data'](curve,3,orbits,generators)
    require(factors == [3,3,3,3,63,63,63] and fixed == 20253807, 'wrong stable cusp factors')
    for prime, expected in ((7,[(3,14),(7,3)]),(13,[(2,2),(3,17),(7,3)])):
        method['admissible'](3,54,prime)
        operator = method['SYMBOLS']['upper_operator'](curve,prime)
        count = method['SYMBOLS']['reduction_order'](curve,prime,operator)
        factorization = method['CERT']['factor'](count)
        require(factorization == expected, 'unexpected split reduction order')
        print(f'q={prime}: #J(F_q)={count}, factorization={factorization}')
    print('At q=7 exclude ell outside {3,7}; at q=13 the 7-part is exactly 7^3, already in C.')


def execute(task):
    if task == 'plane-labels':
        module('plane_labels')['check']()
    elif task == 'split-sensitivity':
        module('split_sensitivity')['check'](printed())
    elif task == 'local-inputs':
        module('local_inputs')['verify']()
    elif task in ('local-without-periods', 'alter-local-coordinate'):
        module('local_only')['run'](task == 'alter-local-coordinate')
    elif task == 'bounds':
        bounds()
    elif task == 'prime-to-three':
        prime_to_three()
    elif task == 'push':
        module('push')['level_63']()
    elif task in ('printed-functions', 'alter-wild-image', 'alter-cusp-orbit'):
        module('printed_functions')['run'](task)
    elif task in ('tate', 'plane', 'closed-point', 'algebraic-tate', 'dictionary'):
        names = {'tate':'tate', 'plane':'inert_plane', 'closed-point':'closed_point',
                 'algebraic-tate':'tate_algebraic', 'dictionary':'cusp_dictionary'}
        run_path(str(HERE / (names[task] + '.py')), run_name='__main__')
    elif task == 'alter-row':
        table = printed()
        table[3,9] = (1,'3,9')
        compare_row(table, module('rows')['native'](3,9))
    elif task == 'alter-hecke-prime':
        module('rows')['admissible'](3,54,5)
    elif task == 'alter-divisor':
        algebra = module('closed_point')
        keys, pushes, control = algebra['BASIS']['obtain'](algebra['controls_before_candidates'])
        damaged = pushes[0][:]
        damaged[0] += 1
        algebra['MODEL']['check_product'](algebra['EXP'][0], damaged)
    elif task == 'alter-exponent':
        products = module('products')
        powers = products['products'](28)[0][2].copy()
        powers[0,1] += 1
        products['chart'](powers,products['lift'](products['BASE']))
    else:
        raise ValueError('unknown computation')
    if task.startswith('alter-'):
        raise RuntimeError('altered input was accepted')


if __name__ == '__main__':
    try:
        require(len(argv) == 2, 'one computation name is required')
        execute(argv[1])
    except (ValueError, ArithmeticError) as error:
        print('REFUSED:', error)
        raise SystemExit(2)
    except OSError as error:
        print('ENVIRONMENT ERROR:', error)
        raise SystemExit(3)
    except RuntimeError as error:
        print('INVALID CONTROL:', error)
        raise SystemExit(1)
