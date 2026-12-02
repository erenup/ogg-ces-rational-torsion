"""Replay the three certificates and require the intended rejection of each mutation."""

from pathlib import Path
from subprocess import run
from sys import executable


def main():
    directory = Path(__file__).resolve().parent
    controls = {'geometric': [('bad-edge', 'S relation'), ('flip-s', 'R relation'),
                              ('no-saturation', 'independent known cuspidal character'), ('companion-as-target', 'character separation'),
                              ('missing-orbits', 'incomplete geometric divisor span'), ('wrong-cycle', 'cycle windings')],
                'characters': [('wrong-sign', 'unit sign'), ('omit-ramification', 'exhaustive signed step list')],
                'loop': [('wrong-matrix', 'loop windings'), ('companion-as-target', 'loop character')]}
    for name, changes in controls.items():
        expected = (directory/(name+'.out')).read_bytes()
        for flags in (['-I'], ['-I', '-O']):
            command = [executable, *flags, str(directory/(name+'.py'))]
            result = run(command, capture_output=True, check=False)
            if result.returncode or result.stdout != expected or result.stderr:
                raise ValueError('certificate replay: '+name+' '+str(flags))
            for option, message in changes:
                result = run([*command, '--'+option], capture_output=True, check=False)
                if not result.returncode or result.stderr.splitlines()[-1:] != [('ValueError: '+message).encode().splitlines()[0]]:
                    raise ValueError('mutation not rejected as specified: '+name+' '+option)
        print('PASS', name, 'exact output in both modes and', len(changes), 'negative controls')


if __name__ == '__main__':
    main()
