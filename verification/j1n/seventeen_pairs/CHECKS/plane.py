"""Order-three lifts in the native upper plane; outside input is identified separately."""

from itertools import product
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / 'upper_basis.py'))
PUSH, need = BASE['PUSH'], BASE['need']
MOD = BASE['MODULUS']


def plane():
    curve, geom, native, _, _, _ = PUSH['source'](18)
    deck, _ = PUSH['path_action'](curve, (3, 1, 0, 3))
    _, _, points, ann, _, _, _ = BASE['upper_plane'](curve, geom, native, deck)
    return curve, geom, native, points, ann
