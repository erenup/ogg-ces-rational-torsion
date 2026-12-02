"""Check the 19 point-count screens, including a modular-symbol check at every minimum."""

import argparse
import csv
from math import gcd
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent


def valuation(num, prime):
    need(num > 0, 'nonpositive order')
    count = 0
    while num % prime == 0:
        num //= prime
        count += 1
    return count


def run(mutate):
    probes_by_row, stable = {}, {}
    with (HERE / 'counts.tsv').open() as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            key = int(row['N']), tuple(map(int, row['H'].split(',')))
            probe, number = int(row['r']), int(row['J_Fr'])
            block = probes_by_row.setdefault(key, {})
            need(probe not in block and number > 0, 'duplicate or nonpositive count')
            block[probe] = int(row['g']), number
    with (HERE / 'stable.tsv').open() as stream:
        for lev, label, primary, gen, probe, exponent in csv.reader(stream, delimiter='\t'):
            key = int(lev), tuple(map(int, label.split(',')))
            need(key not in stable, 'duplicate stable row')
            stable[key] = tuple(map(int, (primary, gen, probe, exponent)))
    keys = {(level, gen) for level, cases in DATA['CASES'].items() for gen in (*cases, DATA['CONTROLS'][level])}
    need(len(keys) == 19 and set(stable) == probes_by_row.keys() == keys, 'incomplete row set')
    for level, cases in DATA['CASES'].items():
        groups = {DATA['curve_for'](level, gen).subgroup for gen in (*cases, DATA['CONTROLS'][level])}
        need(len(groups) == len(cases) + 1 and all(2 < len(group) < len(OPERATORS['units'](level)) for group in groups),
             'duplicate subgroup or endpoint control')
    print('N\tH\ttype\tell\tg\tv_C\tv_predicted\tv_gcd\tmin_r\tsharp')
    for level, gen in probes_by_row:
        primary, genus, _, cusp = stable[level, gen]
        control = gen == DATA['CONTROLS'][level]
        primes = DATA['probes'](level, 199)
        values = probes_by_row[level, gen]
        need(sorted(values) == primes and all(size == genus for size, _ in values.values()), 'probe coverage or genus')
        if mutate and (level, gen) == (80, (3, 13)):
            values = {probe: (size, primary * count) for probe, (size, count) in values.items()}
        minimum = valuation(gcd(*(count for _, count in values.values())), primary)
        witness = next(prime for prime in primes if valuation(values[prime][1], primary) == minimum)
        curve = DATA['curve_for'](level, gen)
        need(curve.genus == genus, 'genus from counts differs from compact dimension')
        matrix = OPERATORS['upper_operator'](curve, witness)
        vals, _, _ = FAREY['diagonal'](matrix, primary, 22)
        need(len(vals) == 2 * genus and sum(vals) == 2 * minimum, 'Farey Frobenius determinant disagrees')
        predicted = cusp + int(not control)
        need(minimum >= predicted, f'point count below predicted primary order: {level} {gen}')
        print(level, ','.join(map(str, gen)), 'control' if control else 'excess', primary, genus, cusp,
              predicted, minimum, witness, 'yes' if minimum == predicted else 'no', sep='\t', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutate', action='store_true')
    run(parser.parse_args().mutate)


try:
    CALC = run_path(str(HERE / 'periods.py'))
    DATA, OPERATORS, FAREY, need = (CALC[key] for key in ('DATA', 'OPERATORS', 'FAREY', 'need'))
    if __name__ == '__main__':
        main()
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
