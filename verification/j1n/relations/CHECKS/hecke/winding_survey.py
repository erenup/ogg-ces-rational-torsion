"""Replay every nonzero winding row in the signed survey through N=400."""

import argparse
import csv
import hashlib
import runpy
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SURVEY = HERE.parents[1] / 'data' / 'survey.tsv'
SURVEY_SHA256 = '4b6c7d5a84b7f6257ae2a5c0db9f83947af1e1b58e60b449b1d8be11402229d6'


def need(condition, reason):
    if not condition:
        raise ValueError(reason)



def parse_class(token, generator_count):
    weight, word, proper = token.split(':')
    weight = int(weight)
    need(len(word) == generator_count + 1, 'character word length')
    need(word[0] == str(weight % 2) and all(digit in '01' for digit in word),
         'character parity')
    mask = sum(int(digit) << index for index, digit in enumerate(word[1:]))
    return (weight, 0, mask), bool(int(proper))


def parse_rows():
    need(hashlib.sha256(SURVEY.read_bytes()).hexdigest() == SURVEY_SHA256, 'survey input digest')
    rows = []
    with SURVEY.open(newline='') as stream:
        reader = csv.reader(stream, delimiter='\t')
        header = next(reader)
        need(header == [
            'N', 'factorization', 'H_generators', 'deck_order', 'E', 'local_images',
            'ell2_count:roots', 'ell3_count:roots', 'cusp_inertia', 'H2_order:gens',
            'H3_order:gens', 'quadratic', 'cubic', 'classes_w:chi:proper',
        ], 'survey header')
        for fields in reader:
            need(len(fields) == len(header), 'survey field count')
            if fields[-1] == '-':
                continue
            level = int(fields[0])
            listed = [int(value) for value in fields[2].split(',')]
            need(listed and listed[0] == -1, 'global sign in survey row')
            generators = listed[1:]
            answer = RelativePicard(level, generators)
            need(len(answer.group) == int(fields[3]), 'survey deck order')
            degree = int(fields[4])
            classes, proper = [], []
            for token in fields[-1].split(';'):
                raw_record, is_proper = parse_class(token, len(generators))
                record = answer.cosets[raw_record]
                if any(record):
                    classes.append({'class': list(record), 'proper_pullback_kernel': is_proper})
                    proper.append(is_proper)
            need(classes, 'survey nonzero row has no nonzero class')
            rows.append({
                'level': level,
                'generators': generators,
                'deck_group': list(answer.group),
                'quotient': [degree],
                'classes': classes,
                'survey_proper_flags': proper,
            })
    need(len(rows) == 67 and all(1 <= row['level'] <= 400 for row in rows),
         'nonzero survey range or count')
    return rows


def calibration_row():
    return {
        'level': 195,
        'generators': [8, 14],
        'deck_group': list(RelativePicard(195, [8, 14]).group),
        'quotient': [2],
        'classes': [
            {'class': [0, 0, 2], 'proper_pullback_kernel': True},
        ],
    }


def run_row(index, row, label):
    print(f'RUN {index} {label} N={row["level"]} H={",".join(map(str, row["generators"]))} '
          f'classes={[item["class"] for item in row["classes"]]}')
    results = test_row(row, None)
    need(results and not any(results), 'survey row has a geometrically cuspidal nonzero class')
    flags = ''.join('1' if item['proper_pullback_kernel'] else '0' for item in row['classes'])
    print(f'  survey_proper_flags={flags} all_nonzero_outside_geometric_cusps=True')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--calibration', action='store_true')
    parser.add_argument('--limit', type=int)
    options = parser.parse_args()
    rows = parse_rows()
    if options.limit is not None:
        need(1 <= options.limit <= len(rows), 'survey limit')
        rows = rows[:options.limit]
    for index, row in enumerate(rows, 1):
        run_row(index, row, 'survey')
    if options.calibration:
        row = calibration_row()
        print('RUN calibration N=195 H=8,14 classes=[[0, 0, 2]]')
        results = test_row(row, None)
        need(results == [False, True], 'level-195 outside/inside calibration')
        print('  calibration_outside_inside=True')
    print(f'PASS nonzero_survey_rows={len(rows)} calibration={options.calibration}')


try:
    windings = runpy.run_path(str(HERE / 'windings.py'))
    RelativePicard = windings['RelativePicard']
    test_row = windings['test_row']
    if __name__ == '__main__':
        main()
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'missing or unreadable survey input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
