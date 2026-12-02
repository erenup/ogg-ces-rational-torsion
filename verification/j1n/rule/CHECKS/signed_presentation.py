"""Signed diamond cocycle and inertia comparison in the integral moment presentation."""

from collections import deque
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
from runpy import run_path


ARITHMETIC = run_path(str(Path(__file__).with_name('jh_integer.py')))
constraints, coordinates, dot, hermite, identity, index_of, integral, need, reduce_row, smith = (ARITHMETIC[key] for key in
    ('constraints', 'coordinates', 'dot', 'hermite', 'identity', 'index_of', 'integral', 'need', 'reduce_row', 'smith'))


def signed(value, level):
    return min(value % level, -value % level)


@lru_cache(maxsize=None)
def diamonds(level):
    return tuple(sorted({signed(value, level) for value in range(level) if gcd(value, level) == 1}))


@lru_cache(maxsize=None)
def cyclic(level, generator):
    start = signed(1, level)
    elements = [start]
    following = signed(generator, level)
    while following != start:
        need(following not in elements and gcd(following, level) == 1, 'bad cyclic diamond')
        elements.append(following)
        following = signed(following * generator, level)
    return tuple(sorted(elements))


def join(level, first, second):
    return tuple(sorted({signed(left * right, level) for left in first for right in second}))


def generated(level, generators):
    group = (signed(1, level),)
    for generator in generators:
        if signed(generator, level) not in group:
            group = join(level, group, cyclic(level, generator))
    return group


def generators_of(level, group):
    result = []
    known = (signed(1, level),)
    for generator in sorted(group, key=lambda value: (-len(cyclic(level, value)), value)):
        if generator not in known:
            result.append(generator)
            known = join(level, known, cyclic(level, generator))
    need(known == group, 'not a diamond subgroup')
    return tuple(result)


def subgroups(level):
    small = (signed(1, level),)
    lines = sorted({cyclic(level, unit) for unit in diamonds(level)})
    work, groups = [small], {small}
    for group in work:
        inside = set(group)
        for line in lines:
            if not inside.issuperset(line):
                enlarged = join(level, group, line)
                if enlarged not in groups:
                    groups.add(enlarged)
                    work.append(enlarged)
    return sorted(groups, key=lambda group: (len(group), group))


def sample(vector, function):
    return sum(weight * function(index + 1) for index, weight in enumerate(vector) if weight)


def add_condition(collection, row, modulus):
    common = gcd(modulus, *row)
    modulus //= common
    if modulus != 1:
        residue = tuple(value // common % modulus for value in row)
        opposite = tuple(-value % modulus for value in residue)
        collection.add((modulus, min(residue, opposite)))


def divisor_rows(level, elements):
    return sorted({tuple(sorted({signed(unit * label, level) for unit in elements}))
                   for label in range(1, level // 2 + 1)})


def presentation(level, group, mutation='', parameters=None):
    if len(group) == 1:
        return (), (), (), (), ()
    need(level >= 5, 'unexpected small nontrivial deck group')
    generators = generators_of(level, group) if parameters is None else tuple(parameters)
    need(generated(level, generators) == group, 'incomplete input generators')
    width = len(generators) + 2
    modulus, period = level * gcd(level, 2), 2 * level
    section = ((3, -3, 1), (-2, 3, -1)) if level >= 6 else ((3, -2), (-2, 2))
    need([(sum(vector), sample(vector, lambda label: label**2) % modulus) for vector in section]
         == [(1, 0), (0, 1)], 'wrong integral section')

    def weights(top, upper, label):
        return top * upper * label**2 - upper * level * label + level * (top * label // level)

    @lru_cache(maxsize=None)
    def phase(top, label):
        return weights(top, (top * pow(top, -1, level) - 1) // level, label) % period

    @lru_cache(maxsize=None)
    def difference(top, acting):
        return tuple(sample(vector, lambda label: phase(top, label) - phase(top, signed(acting * label, level)))
                     for vector in section)

    rels = []
    for first, second, orbit in [(12, 0, ()), (0, modulus, ())] + [
            (len(orbit), sum(label**2 for label in orbit) % modulus, orbit)
            for orbit in divisor_rows(level, group)]:
        signs = []
        for generator in generators:
            scalar = (first * sample(section[0], lambda label: phase(generator, label))
                      + second * sample(section[1], lambda label: phase(generator, label))
                      - sum(phase(generator, label) for label in orbit)) % period
            need(scalar % level == 0, 'unit multiplier not a rational sign')
            signs.append(0 if mutation == 'forget-unit-signs' else scalar // level)
        rels.append([first, second, *signs])
    rels.extend([[0, 0, *(2 * value for value in row)] for row in identity(len(generators))])
    relations = hermite(rels, width, 12 * modulus * 2**len(generators))

    equations = set()
    for generator in generators:
        row = [sample(vector, lambda label: label**2 - signed(generator * label, level)**2) for vector in section]
        add_condition(equations, row + [0] * len(generators), modulus)
    turns = {1: (0,) * width}
    queue = deque([1])
    while queue:
        top = queue.popleft()
        for index, generator in enumerate(generators):
            new = signed(top * generator, level)
            step = list(turns[top])
            for col, entry in enumerate(difference(top, generator)):
                step[col] += entry
            step[index + 2] += level
            step = tuple(value % period for value in step)
            if new in turns:
                add_condition(equations, [left - right for left, right in zip(step, turns[new])], period)
            else:
                turns[new] = step
                queue.append(new)
    need(sorted(turns) == list(group), 'incomplete Cayley graph')

    def kernel(conditions):
        ordered = sorted(conditions)
        need(all(dot(row, relation) % mod == 0 for mod, row in ordered for relation in relations),
             'a proposed boundary does not satisfy descent')
        lattice = constraints(width, [(row, mod) for mod, row in ordered])
        inclusion = [integral(coordinates(row, lattice)) for row in relations]
        factors = tuple(smith(inclusion))
        need(index_of(relations) == prod(factors) * index_of(lattice), 'incorrect subgroup index')
        need(all(len(group) % factor == 0 for factor in factors), 'cohomology not killed by deck order')
        return factors, lattice

    cohomology, unrestricted = kernel(equations)
    elliptic = set()
    for trace in (0, -1):
        for top in range(level):
            deck = signed(top, level)
            if deck not in group or (top * (trace - top) - 1) % level:
                continue
            need(deck != 1, 'elliptic stabilizer upstairs')
            upper = (top * (trace - top) - 1) // level
            for other in diamonds(level):
                row = [6 * value for value in turns[deck]]
                for col, vector in enumerate(section):
                    moved = sample(vector, lambda label: weights(top, upper, signed(other * label, level)))
                    row[col] += 6 * (difference(other, deck)[col] + moved) + level * (trace - 3) * sum(vector)
                add_condition(elliptic, row, 6 * period)
    if mutation != 'skip-elliptic':
        equations.update(elliptic)
    excess, lattice = kernel(equations) if elliptic else (cohomology, unrestricted)
    return cohomology, excess, relations, lattice, generators


