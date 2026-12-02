"""Compare the displayed functions, cusp orders and norm images with the arithmetic."""

from pathlib import Path
from re import findall, fullmatch
from runpy import run_path


HERE = Path(__file__).resolve().parent


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def pairs(text):
    return [tuple(map(int, pair)) for pair in findall(r'\((\d+),(\d+)\)', text)]


def norm_list(text):
    rows = [line for line in text.splitlines() if line.startswith('    (') and
            fullmatch(r'\s*(?:\(\d,\d\)\s*)+[.,]?', line)]
    values = pairs(' '.join(rows))
    require(values == sorted(set(values)), 'repeated or unsorted printed norm image')
    return set(values)


def check(algebraic_text, product_text):
    algebra = run_path(str(HERE/'closed_point.py'))
    siegel = run_path(str(HERE/'products.py'))
    local = run_path(str(HERE/'tate_units.py'))
    model = algebra['MODEL']
    vectors = [tuple(map(int,line.split(':')[1].split())) for line in algebraic_text.splitlines() if line.startswith(('V1:', 'V2:'))]
    require(tuple(vectors) == algebra['BASIS']['VECTORS'], 'printed compact vectors disagree')
    powers = [tuple(map(int,line.split())) for line in algebraic_text.splitlines() if fullmatch(r'\s*-?\d+(?:\s+-?\d+){18}\s*',line)]
    require(tuple(powers) == algebra['EXP'], 'printed algebraic exponents disagree')
    columns = list(zip(*model['columns']()))
    target = algebra['BASIS']['GENERIC']['Surface'](18, (1,17))
    orbits = [tuple(target.cusps[index] for index in orbit) for orbit in target.orbits(3)[0]]
    seen = set()
    for line in algebraic_text.splitlines():
        if not line.startswith('| ('):
            continue
        cells = [cell.strip() for cell in line.strip('|').split('|')]
        keys = pairs(cells[0])
        require(len(cells) == 6 and keys and not seen.intersection(keys), 'invalid printed cusp keys')
        orbit = algebra['SLOTS'].index(keys[0])
        require(tuple(keys) == orbits[orbit] and len(keys) == model['LENGTH'][orbit], 'printed cusp orbit disagrees')
        expected = [sum(power*value for power,value in zip(row,columns[orbit],strict=True)) for row in (algebra['FEXP'],*powers)]
        require(expected == [int(cell.replace('−','-')) for cell in cells[2:5]], 'printed cusp orders disagree')
        if orbit in model['BRANCH']:
            signatures = [model['branch_test'](orbit, row) for row in powers]
            require(signatures == ([(1,0,0)]*2 if cells[5] == 'a+b=0' else [(0,0,0)]*2) and
                    cells[5] in ('none','none after anchor','a+b=0'), 'printed branch restriction disagrees')
        else:
            require(cells[5] == 'split', 'printed split restriction disagrees')
        seen.update(keys)
    require(seen == set(siegel['OLD']['EXPECTED_CUSPS']), 'incomplete printed cusp keys')
    labels = [line for line in product_text.splitlines() if line.startswith('label ')]
    rows = [list(map(int,line.split()[1:])) for line in product_text.splitlines() if line.startswith(('w1 ','w2 '))]
    require(len(labels) == 1 and len(rows) == 2, 'missing Siegel exponent rows')
    for printed, (_, actual, _, _) in zip(rows, siegel['products'](28),strict=True):
        require(pairs(labels[0]) == list(actual) and printed == list(actual.values()), 'printed Siegel exponents disagree')
    require(norm_list(product_text) == local['norms']((1,8)), 'printed Tate norm image disagrees')
    attempts, image = algebra['PLACES']['wild_determinants'](4+5*model['ROOT'])
    require(attempts == 354294 and norm_list(algebraic_text) == image, 'printed closed-point norm image disagrees')
    print('The printed compact vectors, algebraic and Siegel exponents, sixteen cusp keys with their orbits and orders, and both norm images match the values in the arithmetic modules.')


def run(task):
    algebra = (HERE.parent/'LEVEL_18.md').read_text(encoding='utf-8')
    products = (HERE.parent/'TATE.md').read_text(encoding='utf-8')
    if task == 'alter-wild-image':
        require(products.count('(0,1) (0,8) (1,0)') == 1, 'wild control input not found')
        products = products.replace('(0,1) (0,8) (1,0)', '(0,4) (0,8) (1,0)')
    elif task == 'alter-cusp-orbit':
        first, second = '(0,1),(0,5),(0,7) |', '(1,2),(1,4),(1,8) |'
        require(algebra.count(first) == algebra.count(second) == 1, 'cusp control input not found')
        algebra = algebra.replace(first, '(0,1),(1,4),(0,7) |').replace(second, '(1,2),(0,5),(1,8) |')
    check(algebra,products)
