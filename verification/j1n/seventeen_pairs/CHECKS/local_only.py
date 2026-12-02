"""Replay both local calculations with the shared five compact modules forbidden."""

from pathlib import Path
from runpy import run_path
from sys import addaudithook


HERE = Path(__file__).resolve().parent
FORBIDDEN = {'surface.py', 'certificate.py', 'torsion.py', 'farey.py', 'geometry.py'}


def run(alter=False):
    hits = []
    def block(event, args):
        if event == 'open' and args and isinstance(args[0], (str, bytes)):
            name = Path(args[0].decode() if isinstance(args[0], bytes) else args[0]).name
            if name in FORBIDDEN or any(name.startswith(stem[:-2]) and name.endswith('.pyc') for stem in FORBIDDEN):
                hits.append(name)
                raise PermissionError('shared period library refused: ' + name)
    addaudithook(block)
    boundary = run_path(str(HERE / 'local_inputs.py'))
    data, vectors = boundary['read'](), boundary['printed_vectors']()
    if alter:
        vectors[0][0] = (vectors[0][0] + 1) % 9
    corrected, algebra = boundary['decode'](data, vectors)
    def obtain(callback):
        callback(algebra[2])
        return algebra
    run_path(str(HERE / 'closed_point.py'))['run'](obtain)
    tate = run_path(str(HERE / 'tate.py'))
    tate['radicands']()
    products = tate['UNIT']['products'](28)
    tate['cusps'](products, corrected)
    value, image = tate['LOCAL']['local'](products, tate['EULER'])
    boundary['need'](value not in image, 'missing primary Tate obstruction')
    run_path(str(HERE / 'cusp_dictionary.py'), run_name='__main__')
    run_path(str(HERE / 'tate_algebraic.py'))['main']()
    boundary['need'](not hits, 'a local step attempted to read the compact library')
    print('Five period modules refused throughout; both function pairs, cusp tables, primary non-norms and both cross-evaluations recomputed.')
