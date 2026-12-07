"""Recompute the arithmetic, compare both interpreter modes and test the refusals."""

from pathlib import Path
from subprocess import PIPE, run
from sys import argv, executable


HERE = Path(__file__).resolve().parent
CASES = (
    ('25-5', 'rows.py', ('25-5',), (('smaller-field', 'stable cusp order does not attain the split-count gcd'),)),
    ('46-23', 'rows.py', ('46-23',), (('first-place-only', 'split reductions leave a larger primary upper bound'),)),
    ('35-5', 'rows.py', ('35-5',), (('erase-diamond', 'discarded diamond is nontrivial on compact cycles'),)),
    ('32-4', 'rows.py', ('32-4',), (('triple-orbits', 'split reductions leave a larger primary upper bound'),)),
    ('15-5-5', 'rows.py', ('15-5-5',), (('nonunit-cover', 'cover degree is not invertible on the primary group'),)),
    ('15-15-3', 'rows.py', ('15-15-3',), (('split-only-at-mark', 'place does not split over the stated field'),)),
    ('degree_sanity', 'degree_sanity.py', (), (('unsigned', 'literal Borel order is not the effective degree'),)),
    ('obstructions', 'obstructions.py', (), (('force-untwisted', 'untwisted Hecke rule moves the stable cusp class'),)),
    ('excluded14', 'excluded14.py', (), (
        ('wrong-point', 'candidate is not on the Weierstrass curve'),
        ('wrong-action', 'coefficient action does not fix every geometric cusp'),
        ('omit-infinity', 'split counts and the disjoint involution do not force a unique cusp order'),
    )),
    ('odd2p', 'odd2p.py', (), (
        ('level-14', 'point count is even'),
        ('nonsplit-prime', 'prime does not split completely in Q(zeta_p)'),
    )),
)


def verify():
    used = set()
    for name, program, arguments, controls in CASES:
        for mutation, diagnostic in ((None, None), *controls):
            extra, code = ((mutation,), 2) if mutation else ((), 0)
            stem = '.'.join((name, *extra))
            previous = None
            for mode, options in (('normal', ()), ('optimized', ('-O',))):
                result = run([executable, '-I', *options, '-B', str(HERE / program), *arguments, *extra], stdout=PIPE, stderr=PIPE)
                if result.returncode != code or result.stderr or not result.stdout:
                    raise ValueError(f'{stem} {mode}: unexpected exit or stream: {result.returncode}, {result.stdout!r}, {result.stderr!r}')
                if code == 2 and result.stdout.splitlines()[-1] != ('REFUSED: ' + diagnostic).encode():
                    raise ValueError(f'{stem}: wrong reason for refusal')
                if previous is not None and result.stdout != previous:
                    raise ValueError(f'{stem}: different arithmetic under optimization')
                previous = result.stdout
                target = HERE / 'output' / f'{stem}.{mode}.out'
                used.add(target)
                if target.read_bytes() != result.stdout:
                    raise ValueError(f'{stem} {mode}: computed output differs from stored output')
            print(f'{stem}: exit {code} in both modes')
    if set((HERE / 'output').iterdir()) != used:
        raise ValueError('unaccounted output file')


if __name__ == '__main__':
    if len(argv) != 1:
        raise SystemExit('replay takes no arguments')
    verify()
