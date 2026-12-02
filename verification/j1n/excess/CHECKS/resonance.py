from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
from runpy import run_path


local = run_path(str(Path(__file__).with_name('support.py')))['local']


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def subtract(target, source, factor, modulus):
    for key, value in source.items():
        residue = (target.get(key, 0)-factor*value) % modulus
        if residue:
            target[key] = residue
        else:
            target.pop(key, None)


def member(columns, target, modulus):
    rows = [{key: value % modulus for key, value in column.items() if value % modulus} for column in columns]
    rows = [row for row in rows if row]
    while rows and target:
        scale = min(gcd(value, modulus) for row in rows for value in row.values())
        candidates = [(len(row), index) for index, row in enumerate(rows)
                      if any(gcd(value, modulus) == scale for value in row.values())]
        previous = rows.pop(min(candidates)[1])
        pivot = min(key for key, value in previous.items() if gcd(value, modulus) == scale)
        inverse = pow(previous[pivot]//scale, -1, modulus//scale)
        if target.get(pivot, 0) % scale:
            return False
        if pivot in target:
            subtract(target, previous, target[pivot]//scale*inverse, modulus)
        for row in rows:
            if pivot in row:
                subtract(row, previous, row[pivot]//scale*inverse, modulus)
        rows = [row for row in rows if row]
    return not target


def image(primes, generators, modulus, selected):
    data = [local(prime) for prime in primes]
    lengths = [entry[0] for entry in data]
    points = [point for point in product(*(range(2*length+1) for length in lengths)) if any(point)]
    ids = {point: idx for idx, point in enumerate(points)}
    zero = tuple(0 for _ in primes)
    def move(point, logs, signed):
        answer = []
        for digit, step, length in zip(point, logs, lengths, strict=True):
            if not digit:
                answer.append(0)
            else:
                orientation, offset = divmod(digit-1, length)
                answer.append(1 + length*orientation + (offset + (-step if signed and orientation else step)) % length)
        return tuple(answer)
    relations = []
    for place, prime in enumerate(primes):
        shifts = [0 if prime == other else logs[prime % other] for other, (_, _, logs) in zip(primes, data, strict=True)]
        length, tame, _ = data[place]
        for point in [zero, *points]:
            if point[place]:
                continue
            row = Counter()
            if any(point):
                row[ids[point]] += 1
                row[ids[move(point, shifts, False)]] -= 1
            for digit in range(1, 2*length+1):
                slot = point[:place]+(digit,)+point[place+1:]
                row[ids[slot]] += tame * (prime if digit <= length else 1)
            require(not sum(row.values()) % 3, 'augmentation does not descend')
            relations.append(row)
    columns = []
    for step in range(len(generators)):
        for relation in relations:
            columns.append({len(points)*step+key: value for key, value in relation.items()})
    weight = len(points)*len(generators)
    for idx, point in enumerate(points):
        signature = tuple(0 if not digit else 1 if digit <= length else -1 for digit, length in zip(point, lengths, strict=True))
        vector = Counter({weight: (modulus//3) * int(selected(signature))})
        for step, logs in enumerate(generators):
            vector[len(points)*step+ids[move(point, logs, True)]] += 1
            vector[len(points)*step+idx] -= 1
        columns.append(vector)
    return member(columns, {weight: modulus//3}, modulus)


def main():
    parser = ArgumentParser()
    parser.add_argument('--mutate', action='store_true')
    try:
        options = parser.parse_args()
        primes = (7, 19)
        logs = tuple(local(prime)[2][4] % local(prime)[0] for prime in primes)
        generator = (0, 0) if options.mutate else logs
        all_slots = lambda signature: True
        real = image(primes, [generator], 3, all_slots)
        integral = image(primes, [generator], 27, all_slots)
        trivial = image(primes, [(0, 0)], 27, all_slots)
        require(real and not integral, 'characteristic-three and integral fixed weights were not distinguished')
        require(trivial, 'literal unrestricted subgroup counterexample lost')
        print(f'133;4: Sylow log generator {logs}; image order on characteristic-three fixed vectors={3 if real else 1}.')
        print('At precision 27=3|S| the total image has order one, hence so does the integral image.')
        for tested in ((1,0), (-1,0), (0,1), (0,-1), (1,1), (1,-1), (-1,1), (-1,-1)):
            live = image(primes, [generator], 27, lambda signature: signature == tested)
            print(f'  oriented stratum {tested}: integral image order {3 if live else 1}')
        for tested in ((1,0),(0,1),(1,1)):
            live = image(primes, [generator], 27, lambda signature: tuple(map(abs, signature)) == tested)
            print(f'  all orientations on {tested}: integral image order {3 if live else 1}')
        print('133;trivial S: modular weight one exists, as does the integral singleton of weight one.')
    except ValueError as error:
        raise SystemExit('REFUSED: '+str(error)) from error


if __name__ == '__main__':
    main()
