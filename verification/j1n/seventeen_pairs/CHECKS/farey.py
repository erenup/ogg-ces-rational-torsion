"""Integral Manin symbols, geometric cusp periods, and local invariant groups."""

import math
import runpy
from collections import Counter, defaultdict
from pathlib import Path


BASE = runpy.run_path(str(Path(__file__).with_name('geometry.py')))
WIDTH = 32


def need(test, message):
    if not test:
        raise ValueError(message)


def fraction(first, second):
    common = math.gcd(first, second) * (-1 if second < 0 or second == 0 and first < 0 else 1)
    return first//common, second//common


def heilbronn(prime, mutate=False):
    need(BASE['is_prime'](prime), 'not prime')
    matrices = [(1,0,0,prime)]
    if prime == 2:
        matrices.extend(((2,0,0,1),(2,1,0,1),(1,0,1,2)))
    else:
        for residue in range(-(prime//2), prime//2+1):
            first, second, third, fourth = prime, -residue, 0, 1
            matrices.append((first,second,third,fourth))
            numerator, denominator = -prime, residue
            while denominator:
                quotient = ((2*abs(numerator)+abs(denominator))//(2*abs(denominator)))
                quotient *= 1 if numerator*denominator >= 0 else -1
                numerator, denominator = -denominator, numerator-quotient*denominator
                first, second = second, quotient*second-first
                third, fourth = fourth, quotient*fourth-third
                matrices.append((first,second,third,fourth))
    if mutate:
        matrices.pop()
    boundaries = defaultdict(Counter)
    for first, second, third, fourth in matrices:
        need(first*fourth-second*third == prime, 'wrong determinant')
        top, bottom = (first,third) if first % prime or third % prime else (second,fourth)
        line = top*pow(bottom,-1,prime) % prime if bottom % prime else prime
        boundaries[line][fraction(first,third)] += 1
        boundaries[line][fraction(second,fourth)] -= 1
    expected = {(1,0): 1, (0,1): -1}
    need(len(boundaries) == prime+1 and all({key: value for key,value in chain.items() if value}
         == expected for chain in boundaries.values()), 'Heilbronn paths do not telescope')
    return matrices


def unpack(packed, length):
    mask = (1 << WIDTH)-1
    half = 1 << (WIDTH-1)
    result = []
    for _ in range(length):
        entry = ((packed+half) & mask)-half
        result.append(entry)
        packed = (packed-entry) >> WIDTH
    need(packed == 0, 'coordinate overflow')
    return result


def spanning(edges, size, root=0):
    adjacency = [[] for _ in range(size)]
    for index,(start,end) in enumerate(edges):
        adjacency[start].append((end,index,1))
        adjacency[end].append((start,index,-1))
    visited = {root}
    tree = [(root, None, None, 0)]
    for start, *_ in tree:
        for end,index,sign in adjacency[start]:
            if end not in visited:
                visited.add(end)
                tree.append((end,start,index,sign))
    need(len(tree) == size, 'graph disconnected')
    return tree


class Symbols:
    def __init__(self, level):
        self.level = level
        def canon(first,second):
            return min((first % level,second % level),(-first % level,-second % level))
        self.pairs = sorted({canon(first,second) for first in range(level) for second in range(level)
                             if math.gcd(math.gcd(first,second),level) == 1})
        indices = {pair:index for index,pair in enumerate(self.pairs)}
        self.reverse = [indices[canon(second,-first)] for first,second in self.pairs]
        self.rotate = [indices[canon(second,-first-second)] for first,second in self.pairs]
        triangles = []
        triangle_of = {}
        for index in range(len(self.pairs)):
            if index not in triangle_of:
                rotated = self.rotate[index]
                triangle = (index,rotated,self.rotate[rotated])
                need(len(set(triangle)) == 3 and self.rotate[triangle[-1]] == index,'elliptic triangle')
                triangle_of.update((symbol,len(triangles)) for symbol in triangle)
                triangles.append(triangle)
        oriented = [index for index,other in enumerate(self.reverse) if index < other]
        need(len(oriented)*2 == len(indices),'elliptic edge')
        dual_edges = [(triangle_of[index],triangle_of[self.reverse[index]]) for index in oriented]
        dual_tree = spanning(dual_edges,len(triangles))
        used = {edge for _,_,edge,_ in dual_tree}
        chord_ids = [edge for edge in range(len(oriented)) if edge not in used]
        self.chords = [oriented[edge] for edge in chord_ids]
        self.dimension = len(chord_ids)
        balance = [0]*len(triangles)
        expression = [0]*len(self.pairs)
        for slot,edge in enumerate(chord_ids):
            value = 1 << (WIDTH*slot)
            start,end = dual_edges[edge]
            balance[start] += value
            balance[end] -= value
            expression[oriented[edge]] = value
            expression[self.reverse[oriented[edge]]] = -value
        for child,parent,edge,sign in reversed(dual_tree[1:]):
            value = sign*balance[child]
            expression[oriented[edge]] = value
            expression[self.reverse[oriented[edge]]] = -value
            balance[parent] += balance[child]
        need(balance[0] == 0,'dual incidence imbalance')
        self.triangles = triangles
        self.verify_relations(expression)
        self.raw = [0]*(level**2)
        for (first,second),value in zip(self.pairs,expression):
            self.raw[first*level+second] = self.raw[(-first % level)*level+(-second % level)] = value
        cusp = BASE['canonical_cusp']
        endpoints = []
        for pair in self.pairs:
            top,bottom = BASE['representative_with_bottom_row'](pair,level)
            endpoints.append((cusp(top[1],bottom[1],level),cusp(top[0],bottom[0],level)))
        self.cusps = sorted({endpoint for pair in endpoints for endpoint in pair})
        self.cusps.remove((1,0))
        self.cusps.insert(0,(1,0))
        self.cusp_index = {point:index for index,point in enumerate(self.cusps)}
        self.endpoints = [(self.cusp_index[start],self.cusp_index[end]) for start,end in endpoints]
        edges = [self.endpoints[symbol] for symbol in self.chords]
        self.tree = spanning(edges,len(self.cusps))
        tree_edges = {edge for _,_,edge,_ in self.tree}
        self.absolute = [edge for edge in range(self.dimension) if edge not in tree_edges]
        self.genus = len(self.absolute)//2
        need(len(self.absolute) == 2*self.genus == 2+len(indices)//6-len(self.cusps), 'genus mismatch')
        for value in set(expression):
            need(all(abs(entry)<=1 for entry in unpack(value,self.dimension)), 'tree bound')
        for index,(start,end) in enumerate(self.endpoints):
            other = self.endpoints[self.reverse[index]]
            need((end,start)==other,'boundary reversal')
        for tri in self.triangles:
            need(Counter(self.endpoints[index][0] for index in tri) ==
                 Counter(self.endpoints[index][1] for index in tri), 'boundary triangle')

    def verify_relations(self, columns):
        need(all(value == -columns[other] for value,other in zip(columns,self.reverse)), 'S relation')
        need(all(sum(columns[index] for index in triangle) == 0 for triangle in self.triangles), 'R relation')

    def operator(self, matrices, check=True):
        level = self.level
        values = self.raw
        need(sum(abs(matrix[-1]) for matrix in matrices)*(2*len(self.cusps)+1)*3 < (1 << (WIDTH-1)),
             'packed coefficients not bounded')
        columns = [sum(coef*values[((first*top+second*bottom) % level)*level+
                                   (first*right+second*last) % level]
                       for top,right,bottom,last,coef in matrices) for first,second in self.pairs]
        if check:
            self.verify_relations(columns)
        relative = [columns[symbol] for symbol in self.chords]
        paths = [0]*len(self.cusps)
        for child,parent,edge,sign in self.tree[1:]:
            paths[child] = paths[parent]+sign*relative[edge]
        cycles = [relative[edge]+paths[self.endpoints[self.chords[edge]][0]]-
                  paths[self.endpoints[self.chords[edge]][1]] for edge in self.absolute]
        return self.split(cycles), self.split(paths[1:])

    def split(self, columns):
        absolute, boundary = [], []
        for packed in columns:
            raw = unpack(packed,self.dimension)
            ends = [0]*len(self.cusps)
            for entry,symbol in zip(raw,self.chords):
                start,end = self.endpoints[symbol]
                ends[start] -= entry
                ends[end] += entry
            absolute.append([raw[index] for index in self.absolute])
            boundary.append(ends[1:])
        return absolute,boundary

    def scalar_prime(self, prime):
        need(prime % self.level == 1,'splitting prime not 1 mod level')
        maps = [(*matrix,1) for matrix in heilbronn(prime)]+[(1,0,0,1,-(1+prime))]
        (compact,boundary),(cusps,other) = self.operator(maps)
        need(not any(map(any,boundary+other)), 'Hecke splitting fails on boundary')
        return transpose(compact), transpose(cusps)

    def permutation(self, unit, point_model=False):
        scale_top,scale_bottom = (unit,1) if point_model else (1,unit)
        return [self.cusp_index[BASE['canonical_cusp'](scale_top*top,scale_bottom*bottom,self.level)]
                for top,bottom in self.cusps]


def transpose(rows):
    return [list(column) for column in zip(*rows)]


def units(level):
    generated = {1}
    chosen = []
    for value in range(1,level):
        if math.gcd(value,level) == 1 and value not in generated:
            chosen.append(value)
            cycle = [1]
            element = value
            while element != 1:
                cycle.append(element)
                element = element*value % level
            generated = {left*right % level for left in generated for right in cycle}
    return chosen


def diagonal(rows, prime, power, payload=None, track=False):
    modulus = prime**power
    width = len(rows[0]) if rows else 0
    need(all(len(row)==width for row in rows), 'ragged matrix')
    extra = payload if payload is not None else [[] for _ in rows]
    need(len(extra)==len(rows),'payload height')
    work = [[value % modulus for value in row+side] for row,side in zip(rows,extra)]
    transforms = [[int(row==col) for row in range(width)] for col in range(width)] if track else []
    vals = []
    for pivot in range(min(len(work),width)):
        choice = None
        best = power
        for row in range(pivot,len(work)):
            for column in range(pivot,width):
                value = work[row][column]
                if not value:
                    continue
                valuation = 0
                while value % prime == 0:
                    value //= prime
                    valuation += 1
                if valuation < best:
                    choice,best = (row,column),valuation
                if not best:
                    break
            if not best:
                break
        if choice is None:
            break
        row,column = choice
        work[pivot], work[row] = work[row],work[pivot]
        if column != pivot:
            for row_data in work[pivot:]:
                row_data[pivot],row_data[column] = row_data[column],row_data[pivot]
            if track:
                transforms[pivot],transforms[column] = transforms[column],transforms[pivot]
        divisor = prime**best
        base = work[pivot]
        inverse = pow(base[pivot]//divisor,-1,modulus)
        base[pivot:] = [value*inverse % modulus for value in base[pivot:]]
        suffix = base[pivot+1:]
        for target in work[pivot+1:]:
            factor = target[pivot]//divisor
            if factor:
                target[pivot+1:] = [(value-factor*other) % modulus for value,other in zip(target[pivot+1:],suffix)]
                target[pivot] = 0
        if track:
            for column in range(pivot+1,width):
                factor = base[column]//divisor
                if factor:
                    transforms[column] = [(value-factor*other) % modulus for value,other in
                                          zip(transforms[column],transforms[pivot])]
        vals.append(best)
    return vals, [row[width:] for row in work], transforms


def log_image(matrix, prime, power):
    vals,_,_ = diagonal(matrix,prime,power)
    return sum(power-value for value in vals)


