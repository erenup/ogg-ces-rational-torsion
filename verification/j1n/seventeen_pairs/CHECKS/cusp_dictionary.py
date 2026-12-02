"""Select the embeddings in each pair of conjugate cubic cusps."""

from pathlib import Path
from runpy import run_path


model = run_path(str(Path(__file__).with_name('dictionary.py')))
old_context = model['context']
need = model['need']


def context(key):
    value, root = old_context(key)
    top,bottom = key
    if not bottom%3:
        return value,root
    cycle = (1,5,7) if not top else (2,8,4)
    root = (model['THETA']**5)**(7**cycle.index(bottom))
    base = cycle[0]
    signed_unit = next(unit for unit in range(1,18,2) if unit%3 and (unit*base)%18 in (bottom,18-bottom))
    chi = {1:0,8:0,7:1,2:1,4:2,5:2}[signed_unit%9]
    need(root == model['THETA']**5*model['ZETA']**chi, 'cusp phase versus lower-right diamond')
    return value,root


if __name__ == '__main__':
    model['chart'].__globals__['context'] = context
    model['main']()
