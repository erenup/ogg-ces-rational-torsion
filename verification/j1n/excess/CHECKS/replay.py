"""Replay stored exact records serially; select a small sample, the refusals, or all."""

from argparse import ArgumentParser
from pathlib import Path
from subprocess import PIPE, STDOUT, run
import sys


here = Path(__file__).resolve().parent
output = here / 'outputs'
ordinary = {
    'principal': ('principal', ''), 'principal.extended': ('principal', '--extended'), 'principal.zero': ('principal', '--zero'),
    'principal.controls': ('principal', '--controls'), 'compact_control': ('compact_control', ''),
    'loop_survey': ('loops/winding_survey', ''), 'loop_195': ('loops/windings', '--level 195'),
    'coboundary': ('coboundary', ''), 'coboundary.controls': ('coboundary', '--controls'),
    'weyl_incidence': ('weyl_incidence', ''), 'weyl_overlap': ('weyl_overlap', ''), 'norm': ('norm', ''),
    'primary_data': ('primary_data', ''),
    'carry': ('carry', ''), 'binary_pairs': ('binary_pairs', ''), 'support': ('support', ''),
    'support.reverse': ('support', '--reverse'), 'dual_support': ('dual_support', ''), 'dual_support.controls': ('dual_support', '--controls'),
    'support_rows': ('support_rows', ''), 'strata': ('strata', ''), 'resonance': ('resonance', ''),
    'transfer_coh': ('transfer_coh', ''), 'transfer_four': ('transfer_four', ''), 'restricted': ('restricted', ''),
    'vertical': ('vertical', ''), 'vertical.controls': ('vertical', '--controls'), 'phase': ('phase', ''), 'phase.controls': ('phase', '--controls'),
    'socle.controls': ('socle', '--controls'), 'socle.direct': ('socle', '--level 33 --prime 2 --adjoin 2'),
    'winding': ('winding', ''), 'winding.direct': ('winding', '--level 80 --prime 2 --adjoin 3 13'),
    'compact_rows': ('compact_rows', ''), 'ternary': ('ternary', ''), 'eta_character': ('eta_character', ''),
    'orbital_index': ('orbital_index', ''), 'orbital_index.extended': ('orbital_index', '--extended'),
    'orbital_index.controls': ('orbital_index', '--controls'),
    'second_method.1729': ('second_method', '1729'), 'second_method.1729.list': ('second_method', '1729 list'),
    'second_method.controls': ('second_method', 'controls'), 'row_generators': ('row_generators', ''),
    'c1729': ('c1729', ''),
}
negative = {
    'loop_195_edge': ('loops/windings', '--level 195 --mutate edge', 1),
    'loop_195_unsigned': ('loops/windings', '--level 195 --mutate unsigned', 1),
    'loop_80_inside': ('loops/windings', '--level 80 --mutate inside', 1),
    'restricted_edge': ('restricted', '--level 260 --mutate edge', 1), 'restricted_zero': ('restricted', '--level 260 --mutate zero', 1),
    'transfer_coh_degree': ('transfer_coh', '--mutate degree', 1), 'transfer_coh_galois': ('transfer_coh', '--mutate galois', 1),
    'transfer_four_degree': ('transfer_four', '--mutate-degree', 1), 'support_rows_root': ('support_rows', '--mutate root', 1),
    'support_rows_order': ('support_rows', '--mutate order', 1), 'strata_root': ('strata', '--mutate root', 1),
    'strata_scalar': ('strata', '--mutate scalar', 1), 'resonance_bad': ('resonance', '--mutate', 1),
    'winding.plant': ('winding', '--plant-sign', 2), 'ternary.plant': ('ternary', '--drop-face', 2),
    'eta_character_bad': ('eta_character', '--mutate', 1), 'row_generators_residue': ('row_generators', '--mutate residue', 1),
    'c1729_roots': ('c1729', '--mutate keep-roots', 1), 'c1729_frobenius': ('c1729', '--mutate frobenius', 1),
}


def require(truth, message):
    if not truth:
        raise ValueError(message)


def command(program, arguments, code):
    flags = ['-I', '-B'] + (['-O'] if sys.flags.optimize else [])
    result = run([sys.executable, *flags, str(here / (program+'.py')), *arguments.split()], stdout=PIPE, stderr=STDOUT, cwd=here)
    require(result.returncode == code, f'{program} {arguments}: expected exit {code}, got {result.returncode}: {result.stdout[-300:]!r}')
    return result.stdout


def stored(name):
    mode = 'optimized' if sys.flags.optimize else 'normal'
    paths = list(output.glob(f'{name}.{mode}.*'))
    require(len(paths) == 1, 'missing or ambiguous stored record: '+name)
    return paths[0].read_bytes()


def replay(name, row):
    program, arguments, *code = row
    actual = command(program, arguments, code[0] if code else 0)
    require(actual == stored(name), 'changed record: '+name)
    if code:
        require(actual.splitlines()[-1].startswith((b'REFUSED:', b'CONTROLLED REFUSAL:', b'REJECT ')), 'missing refusal: '+name)
    print(name+': '+(actual.splitlines()[-1].decode() if code else 'matched'), flush=True)


def refusals():
    for mutation in ('prime', 'row'):
        mode = 'optimized' if sys.flags.optimize else 'normal'
        result = command('records', '--mutate '+mutation, 2)
        require(result.startswith(b'REFUSED:') and result == (here / 'controls' / f'records.{mutation}.{mode}.out').read_bytes(), 'wrong record control: '+mutation)
        print(f'records.{mutation}: '+result.decode().strip(), flush=True)
    for name, row in negative.items():
        replay(name, row)
    for program, modes in [('weyl_overlap', ('census','weyl','frobenius','degree')), ('support', ('rank','frobenius'))]:
        lines = []
        for mutation in modes:
            last = command(program, '--mutate '+mutation, 1).splitlines()[-1]
            require(last.startswith(b'REFUSED:'), 'missing stated refusal for '+program)
            lines.append(mutation+': status=1, '+last.decode())
        require(('\n'.join(lines)+'\n').encode() == stored(program+'_controls'), 'wrong refusal: '+program)
        print(*lines, sep='\n', flush=True)


def sample():
    raw = command('principal', '--row 80 3 13', 0)
    require(raw.splitlines() == stored('principal').splitlines()[:2], 'principal sample changed')
    raw = command('loops/winding_survey', '--limit 1', 0)
    require(raw.splitlines()[:-1] == stored('loop_survey').split(b'RUN 2 survey')[0].splitlines()
            and raw.splitlines()[-1] == b'PASS nonzero_survey_rows=1 calibration=False', 'loop survey sample changed')
    raw = command('restricted', '--level 260', 0)
    require(raw in stored('restricted') and raw.startswith(b'N=260 ') and raw.endswith(b'  I2=0\n'), 'restricted loop sample changed')
    for name in ('compact_control','principal.controls','socle.controls','winding.direct','weyl_incidence','resonance','weyl_overlap'):
        replay(name, ordinary[name])
    for name in ('winding.plant','restricted_edge','ternary.plant'):
        replay(name, negative[name])
    print('Two survey computations, two character evaluators, and saturation controls matched.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('group', choices=('sample','refusals','all','list'), default='sample', nargs='?')
    choice = parser.parse_args().group
    try:
        if choice == 'list':
            print('records: records.py; records.py --mutate prime; records.py --mutate row')
            for name, (program, arguments, *code) in {**ordinary, **negative}.items():
                print(f'{name}: {program}.py {arguments}'.rstrip())
            for program, mutations in [('weyl_overlap', ('census','weyl','frobenius','degree')), ('support', ('rank','frobenius'))]:
                for mutation in mutations:
                    print(f'{program}_controls: {program}.py --mutate {mutation}')
        else:
            mode = 'optimized' if sys.flags.optimize else 'normal'
            result = command('records', '', 0)
            require(result == (here / 'controls' / f'records.{mode}.out').read_bytes(), 'changed record crosswalk')
            print(result.decode(), end='', flush=True)
            if choice == 'sample':
                sample()
            else:
                if choice == 'all':
                    for name, row in ordinary.items():
                        replay(name, row)
                refusals()
    except (OSError, ValueError) as error:
        print('REFUSED:', error)
        raise SystemExit(2)
