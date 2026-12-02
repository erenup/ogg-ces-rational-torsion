"""Curves and the integral modular-symbol implementation."""

import hashlib
from functools import lru_cache
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
LIB = HERE / 'lib'
CASES = {80: ((3, 13),), 85: ((2,), (3,)), 133: ((3,), (4,), (2,), (17,)),
         160: ((7, 31), (3, 13)), 170: ((43,), (3,)), 195: ((8, 14), (2, 7))}
CONTROLS = {80: (7, 9), 85: (2, 9), 133: (3, 4), 160: (7, 9), 170: (9, 13), 195: (4, 11)}
TARGETS = {80: (3, 13), 85: (2,), 133: (3,)}


def need(condition, message):
    if not condition:
        raise ValueError(message)



@lru_cache(None)
def curve_for(level, generators):
    group = (1, level - 1)
    for generator in generators:
        group = OPERATORS['SURF']['adjoin'](level, group, generator)
    return OPERATORS['Surface'](level, group)


def probes(level, bound):
    primary = 3 if level == 133 else 2
    return [prime for prime in range(2, bound + 1) if prime != primary and level % prime and OPERATORS['prime'](prime)]


try:
    for name, digest in {
        'linear.py': '97758c78b61e37425dbf55dfa258c9dc0e0705d98e5f8f1b9cd1d3a949d2adb0',
        'operators.py': 'dc6282c2dc088cc0b474862412ede06a160b2f4adac3b7e42146a546394decd3',
        'surface.py': '295276a9a101993ded37a367cfaf41b39a594ca34cdd6d95246aecc72b6eb0c5',
        'certificate.py': 'ac5d339e015a7132388fed31ba2ef3d58101134ba123a69202ed8ae8a3e76e0a',
        'torsion.py': 'f12e4bcc93294f58ab16403838f4759bca86677411a454ad50b9ffbbd4236d97',
        'farey.py': 'a53a0f663b60927b1e85b153c2eadeb8973650138c8537cb101f54704f7b95e3',
        'geometry.py': '0b32be302f5b07c57fe159bbe705c058eb0183843e466e8b2682e9ecf6abc76d',
    }.items():
        need(hashlib.sha256((LIB / name).read_bytes()).hexdigest() == digest, 'modular-symbol source: ' + name)

    RED = run_path(str(LIB / 'linear.py'))
    OPERATORS, FAREY, CERT = (RED[key] for key in ('OPERATORS', 'FAREY', 'CERT'))
    transpose = FAREY['transpose']
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
