"""Identify the nine upper cosets by the action on the two printed cusp divisors."""

from itertools import product
from pathlib import Path
from re import MULTILINE, findall, fullmatch
from runpy import run_path


HERE = Path(__file__).resolve().parent
PUSH = run_path(str(HERE / 'push.py'))
need, mul, size, tr = (PUSH[key] for key in ('need', 'multiply', 'size', 'transpose'))


def join(first, second):
    return [list(left) + list(right) for left, right in zip(first, second, strict=True)]


def printed_divisors(curve):
    text = (HERE.parent / 'LEVEL_18.md').read_text()
    need(text.count('Nonzero coefficients of Dᵢ/28') == 1, 'divisor scale')
    result = []
    for index, cells in findall(r'^\| ([12]) \| ([^|]+) \|$', text, flags=MULTILINE):
        coeffs = [0] * len(curve.cusps)
        for cell in cells.replace('−', '-').split('; '):
            match = fullmatch(r'([+-]\d+) at (∞|\(\d+,\d+\)(?:,\(\d+,\d+\))*)', cell)
            need(match is not None, 'unreadable divisor coefficient')
            places = [(1, 0)] if match[2] == '∞' else [tuple(map(int, key)) for key in findall(r'\((\d+),(\d+)\)', match[2])]
            for key in places:
                slot = curve.cusp_index[key]
                need(coeffs[slot] == 0, 'repeated divisor coefficient')
                coeffs[slot] = 28 * int(match[1])
        need(sum(coeffs) == 0 and int(index) == len(result) + 1, 'divisor degree or order')
        need(all(len({coeffs[slot] for slot in orbit}) == 1 for orbit in curve.orbits(3)[0]), 'divisor not stable')
        result.append(coeffs)
    need(len(result) == 2, 'missing divisor')
    return tr(result)


def check():
    curve, geom, native, rational, star, _ = PUSH['source'](18)
    deck, perm = PUSH['path_action'](curve, (3, 1, 0, 3))
    PUSH['check_cusp_map'](deck, geom, geom, perm)
    unit = [[int(row == col) for col in range(len(deck))] for row in range(len(deck))]
    delta = PUSH['add'](deck, unit, -1)
    trace = mul(PUSH['annihilator'](rational), PUSH['add'](unit, star))
    stack = PUSH['native_operator'](curve, star, 5) + trace + mul(trace, deck)
    upper = tr(PUSH['kernel'](stack, native, 9))
    vectors = tr(run_path(str(HERE / 'local_inputs.py'))['printed_vectors']())
    scaled = [[27 * entry for entry in row] for row in vectors]
    need(PUSH['vanishes'](mul(stack, scaled)) and size(join(native, scaled)) == size(upper), 'vectors do not span U/C3')
    divisor = printed_divisors(curve)
    den, periods = PUSH['CERT']['periods'](curve, 109)
    need((den, periods) == PUSH['CERT']['periods'](curve, 163) and den % 9 == 0, 'source periods')
    full = PUSH['integer_product']([[0] + row for row in periods], divisor)
    moved = PUSH['integer_product'](delta, vectors)
    need(all((9 * actual - den * expected) % (9 * den) == 0 for vals, refs in zip(full, moved, strict=True)
             for actual, expected in zip(vals, refs, strict=True)), 'printed divisors do not label the printed vectors')
    classes = mul(geom, divisor)
    need(classes == mul(delta, scaled), 'primary divisor images differ')
    delta_c, delta_u = mul(delta, native), mul(delta, upper)
    need(size(join(native, delta_u)) == size(native), 'delta(U) not in C3')
    span = join(delta_c, classes)
    need(size(span) == size(delta_u) == size(join(span, delta_u)), 'divisor classes do not span the image')
    image_index = PUSH['SYMBOLS']['divisible'](size(delta_u), size(delta_c))
    domain_index = PUSH['SYMBOLS']['divisible'](size(upper), size(native))
    tests = mul(PUSH['annihilator'](delta_c), classes)
    labels = {(first, second): tuple((first * left + second * right) % PUSH['modulus'] for left, right in tests)
              for first, second in product(range(3), repeat=2)}
    zeros = [pair for pair, label in labels.items() if not any(label)]
    need(zeros == [(0, 0)] and len(set(labels.values())) == domain_index == image_index == 9 and
         all(3 * val % PUSH['modulus'] == 0 for label in labels.values() for val in label), 'kernel or exponent of plane labels')
    print('|C3|, |U|, |delta(C3)|, |delta(U)|:', size(native), size(upper), size(delta_c), size(delta_u))
    print('delta(U) lies in C3; delta(C3) + <[D1],[D2]> = delta(U).')
    print('domain index, image index, kernel order:', domain_index, image_index, domain_index // image_index)
    print('coefficient pairs with a[D1]+b[D2] in delta(C3):', zeros, '; distinct images killed by 3:', len(set(labels.values())))
    print('Full periods and printed divisors: delta(V1)=[D1], delta(V2)=[D2]; each label selects one coset modulo C3.')
