"""Coarse integral Farey homology for signed intermediate diamond groups."""

from collections import Counter
from functools import lru_cache
from math import gcd, lcm
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
CERT = runpy.run_path(str(HERE / 'lib/certificate.py'))
FAREY = CERT['BASE']
need = FAREY['need']
span = FAREY['spanning']
width = FAREY['WIDTH']


@lru_cache(None)
def units(level):
    return tuple(value for value in range(level) if gcd(value, level) == 1)


def adjoin(level, subgroup, generator):
    result = set(subgroup)
    power = generator
    while power not in subgroup:
        result.update(power * unit % level for unit in subgroup)
        power = power * generator % level
    return tuple(sorted(result))


@lru_cache(None)
def subgroups(level):
    base = tuple(sorted({1 % level, -1 % level}))
    result = {base: ()}
    queue = [base]
    for subgroup in queue:
        for unit in units(level):
            if unit not in subgroup:
                larger = adjoin(level, subgroup, unit)
                if larger not in result:
                    result[larger] = (*result[subgroup], unit)
                    queue.append(larger)
    need(all(all(left * right % level in subgroup for left in subgroup for right in subgroup)
             for subgroup in result), 'nonclosed subgroup')
    return result


class Surface(FAREY['Symbols']):
    def __init__(self, level, subgroup, mutation=''):
        self.level = level
        self.subgroup = subgroup
        labels = {}
        self.pairs = []
        for first in range(level):
            for second in range(level):
                pair = first, second
                if gcd(first, second, level) != 1 or pair in labels:
                    continue
                index = len(self.pairs)
                self.pairs.append(pair)
                orbit = {(unit * first % level, unit * second % level) for unit in subgroup}
                need(len(orbit) == len(subgroup) and orbit.isdisjoint(labels), 'diamond stabilizer on rows')
                labels.update(dict.fromkeys(orbit, index))
        self.reverse = [labels[second, -first % level] for first, second in self.pairs]
        self.rotate = [labels[second, (-first - second) % level] for first, second in self.pairs]
        triangles, triangle_of = [], {}
        for index, rotated in enumerate(self.rotate):
            if index not in triangle_of:
                triangle = (index,) if index == rotated else (index, rotated, self.rotate[rotated])
                need(self.rotate[triangle[-1]] == index, 'triangle period')
                triangle_of.update(dict.fromkeys(triangle, len(triangles)))
                triangles.append(triangle)
        self.triangles = triangles
        oriented = [idx for idx, other in enumerate(self.reverse) if idx < other]
        self.ell2 = len(self.pairs) - 2 * len(oriented)
        self.ell3 = sum(len(triangle) == 1 for triangle in triangles)
        dual = [(triangle_of[idx], triangle_of[self.reverse[idx]]) for idx in oriented]
        tree = span(dual, len(triangles))
        tree_edges = {edge for _, _, edge, _ in tree}
        chords = [edge for edge in range(len(oriented)) if edge not in tree_edges]
        self.chords = [oriented[edge] for edge in chords]
        self.dimension = len(chords)
        balance = [0] * len(triangles)
        expression = [0] * len(self.pairs)
        for slot, edge in enumerate(chords):
            value = 1 << (width * slot)
            start, end = dual[edge]
            balance[start] += value
            balance[end] -= value
            expression[oriented[edge]] = value
            expression[self.reverse[oriented[edge]]] = -value
        for child, parent, edge, sign in reversed(tree[1:]):
            value = sign * balance[child]
            expression[oriented[edge]] = value
            expression[self.reverse[oriented[edge]]] = -value
            balance[parent] += balance[child]
        need(balance[0] == 0, 'dual incidence mismatch')
        if mutation == 'elliptic':
            expression[next(triangle[0] for triangle in triangles if len(triangle) == 1)] = 1
        need(all(expression[triangle[0]] == 0 for triangle in triangles if len(triangle) == 1),
             'elliptic face is not primitive')
        self.verify_relations(expression)
        need(all(max(map(abs, FAREY['unpack'](value, self.dimension)), default=0) <= 1
                 for value in set(expression)), 'unbounded tree coordinates')
        self.raw = [0] * level ** 2
        for (first, second), idx in labels.items():
            self.raw[first * level + second] = expression[idx]
        self.key_table = {}
        for down in range(level):
            divisor = gcd(down, level)
            for top in range(divisor):
                if gcd(top, divisor) != 1 or (top, down) in self.key_table:
                    continue
                orbit = {(pow(unit, -1, level) * top % divisor, unit * down % level) for unit in subgroup}
                need(orbit.isdisjoint(self.key_table), 'cusp orbit overlap')
                self.key_table.update(dict.fromkeys(orbit, min(orbit)))
        infinity = self.key(1, 0)
        self.cusps = [infinity] + sorted(set(self.key_table.values()) - {infinity})
        self.cusp_index = {point: idx for idx, point in enumerate(self.cusps)}
        self.endpoints, fricke = [], {}
        for pair in self.pairs:
            top, bottom = FAREY['BASE']['representative_with_bottom_row'](pair, level)
            ends = []
            for num, den in zip(reversed(top), reversed(bottom)):
                point = self.cusp_index[self.key(num, den)]
                ends.append(point)
                divisor = gcd(den, level)
                image = self.cusp_index[self.key(-den // divisor, (level // divisor) * num)]
                need(fricke.setdefault(point, image) == image, 'Fricke not well defined on endpoint lifts')
            self.endpoints.append(tuple(ends))
        self.fricke = [fricke[idx] for idx in range(len(self.cusps))]
        need(all(self.fricke[other] == idx for idx, other in enumerate(self.fricke)), 'Fricke not involutive')
        for idx, (start, end) in enumerate(self.endpoints):
            need(self.endpoints[self.reverse[idx]] == (end, start), 'reversed cusp boundary')
        for triangle in triangles:
            need(Counter(self.endpoints[idx][0] for idx in triangle) ==
                 Counter(self.endpoints[idx][1] for idx in triangle), 'elliptic/triangle boundary')
        translation = [labels[first, (first + second) % level] for first, second in self.pairs]
        visited, distinct = set(), set()
        for idx in range(len(translation)):
            if idx in visited:
                continue
            end = self.endpoints[idx][1]
            need(end not in distinct, 'duplicate parabolic orbit')
            distinct.add(end)
            current = idx
            while current not in visited:
                need(self.endpoints[current][1] == end, 'wrong parabolic cusp')
                visited.add(current)
                current = translation[current]
            need(current == idx, 'not a parabolic cycle')
        need(len(distinct) == len(self.cusps), 'missing cusp')
        edges = [self.endpoints[idx] for idx in self.chords]
        self.tree = span(edges, len(self.cusps))
        boundary_tree = {edge for _, _, edge, _ in self.tree}
        self.absolute = [edge for edge in range(self.dimension) if edge not in boundary_tree]
        self.genus = len(self.absolute) // 2
        need(len(self.absolute) == 2 * self.genus and 12 * self.genus ==
             12 + len(self.pairs) - 3 * self.ell2 - 4 * self.ell3 - 6 * len(self.cusps), 'coarse genus')
        need(bool(self.ell2) == any((unit ** 2 + 1) % level == 0 for unit in subgroup) and
             bool(self.ell3) == any((unit ** 2 - unit + 1) % level == 0 for unit in subgroup),
             'elliptic roots disagree with fixed symbols')
        degree = len(units(level)) // len(subgroup)
        expected_cusps = sum(len(units(divisor)) * len(units(level // divisor)) //
                             len({unit % lcm(divisor, level // divisor) for unit in subgroup})
                             for divisor in range(1, level + 1) if level % divisor == 0)
        need(self.ell2 == degree * sum((unit ** 2 + 1) % level == 0 for unit in subgroup) and
             self.ell3 == degree * sum((unit ** 2 - unit + 1) % level == 0 for unit in subgroup) and
             len(self.cusps) == expected_cusps, 'Jeon-Kim cusp/elliptic counts')

    def key(self, top, down):
        return self.key_table[top % gcd(down, self.level), down % self.level]

    def permutation(self, unit, point_model=False):
        return [self.cusp_index[self.key(unit * top, down) if point_model else self.key(top, unit * down)]
                for top, down in self.cusps]

    def orbits(self, conductor, mutation=''):
        field_units = [unit for unit in units(self.level) if (unit - 1) % conductor == 0]
        perms = [self.permutation(unit) for unit in field_units]
        for unit, perm in zip(field_units, perms):
            point = self.permutation(unit, True)
            need(perm[0] == 0 and all(self.fricke[perm[idx]] == point[self.fricke[idx]]
                                      for idx in range(len(perm))), 'point/mu descent mismatch')
        if mutation == 'field':
            perms = [self.permutation(unit) for unit in units(self.level)]
        groups = sorted({tuple(sorted({perm[idx] for perm in perms})) for idx in range(len(self.cusps))})
        need(groups[0] == (0,) and sorted(idx for orbit in groups for idx in orbit) == list(range(len(self.cusps))),
             'Galois orbits do not partition the cusps')
        generators, generated = [], (1 % self.level,)
        for unit in field_units:
            if unit not in generated:
                generators.append(self.permutation(unit))
                generated = adjoin(self.level, generated, unit)
        need(generated == tuple(field_units), 'Galois group generation')
        return groups, generators
