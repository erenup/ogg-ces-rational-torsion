"""The altered inputs must be rejected for the indicated reasons."""

from pathlib import Path
import subprocess
import sys


checker = Path(__file__).with_name('twists.py')
flags = ['-I', '-B'] + (['-O'] if sys.flags.optimize else [])
for level, mutation, message in (
    (170, 'trivial', 'witness does not have the indicated order modulo geometric cusps'),
    (133, 'boundary', 'unstable integral residue lift'),
    (170, 'galois', 'inconsistent embedded primary groups'),
):
    result = subprocess.run([sys.executable, *flags, str(checker), '--level', str(level), '--mutate', mutation],
                            capture_output=True, text=True)
    if (result.returncode != 1 or result.stderr or
            result.stdout.splitlines()[-1:] != ['CONTROLLED REFUSAL: ' + message]):
        print('CONTROLLED REFUSAL: unexpected child result')
        raise SystemExit(1)
    print(f'REJECT {level} {mutation}: {message}')
