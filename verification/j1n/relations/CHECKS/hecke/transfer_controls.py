"""Require four specified failures of the transfer certificate."""

from pathlib import Path
import subprocess
import sys


checker = Path(__file__).with_name('transfer.py')
flags = ['-I', '-B'] + (['-O'] if sys.flags.optimize else [])
for level, change, message in (
    (85, 'count', 'Frobenius determinant is not a square'),
    (160, 'sign', 'sign point is geometrically cuspidal'),
    (160, 'transfer', 'push-pull is not degree two'),
    (160, 'skip-cover', 'last multiples escape the geometric cusp group'),
):
    result = subprocess.run([sys.executable, *flags, str(checker), '--level', str(level), '--mutate', change],
                            capture_output=True, text=True)
    if (result.returncode != 1 or result.stderr or
            result.stdout.splitlines()[-1:] != ['CONTROLLED REFUSAL: ' + message]):
        print('CONTROLLED REFUSAL: unexpected child result')
        raise SystemExit(1)
    print(f'REJECT {level} {change}: {message}')
