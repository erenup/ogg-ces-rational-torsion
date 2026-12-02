"""Require the four primary negative controls to fail for their specified reasons."""

import subprocess
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
CASES = (
    ('periods.py', ['--level', '80', '--power', '1'], 'period precision too small'),
    ('roots.py', ['--level', '85', '--mutate', 'boundary'], 'unstable integral residue lift'),
    ('roots.py', ['--level', '80', '--mutate', 'drop-roots'], 'upper coset remains undecided: (0, 0, 0, 1)'),
    ('screen.py', ['--mutate'], 'Farey Frobenius determinant disagrees'),
)
for filename, options, reason in CASES:
    flags = ['-I', '-B'] + (['-O'] if sys.flags.optimize else [])
    result = subprocess.run([sys.executable, *flags, str(HERE / filename), *options], text=True, capture_output=True)
    if (result.returncode != 1 or result.stderr or
            result.stdout.splitlines()[-1:] != ['CONTROLLED REFUSAL: ' + reason]):
        print('CONTROLLED REFUSAL: unexpected child result')
        raise SystemExit(1)
    print('REJECT', filename, *options, ':', reason)
