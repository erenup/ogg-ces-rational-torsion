"""Geometric Siegel-unit periods vs. two specified diamond characters at 195, and the cycle gamma_0 of the paper."""

from collections import deque
from math import gcd
from sys import argv


LEVEL = 195


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def subgroup(*generators):
    result = {1}
    for generator in generators:
        previous = result.copy()
        power = generator
        while power not in previous:
            result.update(power * entry % LEVEL for entry in previous)
            power = power * generator % LEVEL
    return result


def paths(control):
    group = subgroup(-1, 187, 181)
    second_kernel = subgroup(-1, 187**2, 181)
    first_kernel = second_kernel if control == '--companion-as-target' else subgroup(-1, 187)
    kernels = (first_kernel, second_kernel, subgroup(-1, 47))
    need(len(group) == 16 and all(len(kernel) == 8 and kernel < group for kernel in kernels), 'groups')
    deck_bits = {unit: sum(int(unit not in kernel) << bit for bit, kernel in enumerate(kernels)) for unit in group}
    units = [unit for unit in range(LEVEL) if gcd(unit, LEVEL) == 1]
    factors = {}
    for unit in units:
        if unit not in factors:
            factors.update({unit * other % LEVEL: unit for other in group})
    quotient = sorted(set(factors.values()))
    pairs = [(left, right) for left in range(LEVEL) for right in range(LEVEL) if left or right]
    orbit = {}
    for left, right in pairs:
        divisor = gcd(left, LEVEL)
        key = (left, right % divisor)
        if key not in orbit:
            for unit in group:
                orbit[pow(unit, -1, LEVEL) * left % LEVEL, unit * right % divisor] = key
    names = sorted(set(orbit.values()))
    indices = {name: pos for pos, name in enumerate(names)}
    slot = lambda left, right: indices[orbit[left, right % gcd(left, LEVEL)]]
    labels = [(left, right, slot(left, right)) for left, right in pairs]
    perms = {unit: [slot(pow(unit, -1, LEVEL)*left % LEVEL, unit*right) for left, right in names]
             for unit in quotient}
    representatives = []
    where = {}
    sedges, tedges = [], []
    bern = [LEVEL**2 + 6*value*(value-LEVEL) for value in range(LEVEL)]
    saw = [0] + [2*value-LEVEL for value in range(1, LEVEL)]
    for down, diag in pairs:
        if gcd(down, diag, LEVEL) != 1 or (down, diag) in where:
            continue
        top, other = next((top, other) for top in range(LEVEL) for other in range(LEVEL)
                          if (top*diag-other*down) % LEVEL == 1)
        turn = [0]*len(names)
        shift = [0]*len(names)
        for left, right, index in labels:
            vert = (left*top+right*down) % LEVEL
            horiz = (left*other+right*diag) % LEVEL
            turn[index] += (3 if control == '--flip-s' else -3)*saw[vert]*saw[horiz]
            shift[index] += bern[vert]
        for unit in quotient:
            pos = len(representatives)
            first, second = unit*down % LEVEL, unit*diag % LEVEL
            representatives.append((first, second))
            for multi in group:
                point = (multi*first % LEVEL, multi*second % LEVEL)
                need(point not in where, 'bottom-row stabilizer')
                where[point] = pos, deck_bits[multi]
            sedges.append([turn[col] for col in perms[unit]])
            tedges.append([shift[col] for col in perms[unit]])
    count = len(representatives)
    need(count == 2016, 'coset count')
    if control == '--bad-edge':
        sedges[0][0] += 1
    inversions = [where[second, -first % LEVEL] for first, second in representatives]
    shifts = [where[first, (first+second) % LEVEL] for first, second in representatives]
    thirds = [(shifts[rev][0], sign ^ shifts[rev][1]) for rev, sign in inversions]
    redges = [[left+right for left, right in zip(turn, tedges[rev])]
              for turn, (rev, _) in zip(sedges, inversions)]
    for pos, (rev, sign) in enumerate(inversions):
        need(inversions[rev] == (pos, sign) and all(left == -right for left, right in zip(sedges[pos], sedges[rev])), 'S relation')
    for pos, (rot, sign) in enumerate(thirds):
        end, next_sign = thirds[rot]
        need(thirds[end] == (pos, sign ^ next_sign) and
             all(not sum(entries) for entries in zip(redges[pos], redges[rot], redges[end])), 'R relation')
    graph = [[] for _ in representatives]
    edges = []
    for pos in range(count):
        for (dest, sign), row, keep in ((inversions[pos], sedges[pos], pos < inversions[pos][0]),
                (thirds[pos], redges[pos], pos != max(pos, thirds[pos][0], thirds[thirds[pos][0]][0]))):
            if keep:
                number = len(edges)
                edges.append((pos, dest, sign, row))
                graph[pos].append((dest, sign, row, 1, number))
                graph[dest].append((pos, sign, row, -1, number))
    root = where[0, 1][0]
    tree = set()
    weights = {root: ([0]*len(names), 0)}
    queue = deque([root])
    while queue:
        pos = queue.popleft()
        previous, char = weights[pos]
        for dest, sign, row, direction, number in graph[pos]:
            if dest not in weights:
                weights[dest] = ([left+direction*right for left, right in zip(previous, row)], char ^ sign)
                tree.add(number)
                queue.append(dest)
    need(len(weights) == count, 'connectivity')
    cycles, chars = [], []
    for number, (pos, dest, sign, row) in enumerate(edges):
        if number not in tree:
            cycles.append([left+edge-right for left, edge, right in zip(weights[pos][0], row, weights[dest][0])])
            chars.append(weights[pos][1] ^ sign ^ weights[dest][1])
    seen = set()
    cusps = []
    for pos in range(count):
        if pos in seen:
            continue
        current, width, char = pos, 0, 0
        while current not in seen:
            seen.add(current)
            need(tedges[pos] == tedges[current], 'varying cusp order')
            current, sign = shifts[current]
            char ^= sign
            width += 1
        need(current == pos and not char and width == LEVEL//gcd(representatives[pos][0], LEVEL), 'parabolic lift')
        cusps.append([width*entry for entry in tedges[pos]])
    need(len(cusps) == 48 and len(cycles) == 337 and all(not sum(col) for col in zip(*cusps)), 'surface and divisor degree')
    return names, cusps, cycles, chars


def pivots(rows):
    basis = {}
    chosen = []
    for index, column in enumerate(zip(*rows)):
        vector = list(column)
        for slot, pivot in basis.items():
            multi = vector[slot] % 65537
            vector = [(left-multi*right) % 65537 for left, right in zip(vector, pivot)]
        slot = next((pos for pos, entry in enumerate(vector) if entry % 65537), None)
        if slot is not None:
            unit = pow(vector[slot], -1, 65537)
            basis[slot] = [entry*unit % 65537 for entry in vector]
            chosen.append(index)
    need(len(chosen) == len(rows)-1, 'incomplete geometric divisor span')
    return chosen


def parity(vector):
    return sum((entry & 1) << pos for pos, entry in enumerate(vector))


def local_basis(columns, saturate=True):
    basis = []
    divisions = 0
    for raw in columns:
        vector = list(raw)
        while True:
            for pivot, previous, _ in basis:
                if vector[pivot] & 1:
                    vector = [left-right for left, right in zip(vector, previous)]
            mask = parity(vector)
            if mask:
                basis.append(((mask & -mask).bit_length()-1, vector, mask))
                break
            need(any(vector), 'rationally dependent period columns')
            if not saturate:
                break
            vector = [entry//2 for entry in vector]
            divisions += 1
    return basis, divisions


def belongs(vector, basis):
    mask = parity(vector)
    for pivot, _, other in basis:
        if (mask >> pivot) & 1:
            mask ^= other
    return not mask


def main():
    need(len(argv) <= 2, 'unknown control')
    control = argv[1] if len(argv) == 2 else None
    need(control in (None, '--bad-edge', '--flip-s', '--no-saturation', '--companion-as-target', '--missing-orbits', '--wrong-cycle'), 'unknown control')
    names, cusps, cycles, chars = paths(control)
    if control == '--missing-orbits':
        cusps = [row[:20] for row in cusps]
    chosen = pivots(cusps)
    columns = [[row[index] for row in cycles] for index in chosen]
    basis, divisions = local_basis(columns, control != '--no-saturation')
    results = [belongs([(sign >> bit) & 1 for sign in chars], basis) for bit in (0, 1, 2)]
    need(results[1], 'independent known cuspidal character')
    need(results == [False, True, False], 'character separation')
    need(len(set(chars)) == 4 and all((sign.bit_count() % 2) == 0 for sign in chars), 'three deck characters')
    print(f'cosets=2016 cusps={len(cusps)} free_cycles={len(cycles)} orbit_products={len(names)} cusp_rank={len(chosen)} dyadic_divisions={divisions}')
    print(f'saturated membership: kernel <-1,187> = {results[0]}; kernel <-1,187^2,181> = {results[1]}; kernel <-1,47> = {results[2]}')
    target = parity(chars)
    for pivot, _, mask in basis:
        if (target >> pivot) & 1:
            target ^= mask
    witness = target & -target
    for pivot, _, mask in reversed(basis):
        if (witness & mask).bit_count() % 2:
            witness ^= 1 << pivot
    need((witness & parity(chars)).bit_count() % 2 and
         all(not (witness & mask).bit_count() % 2 for _, _, mask in basis), 'separating functional')
    print('separating cycle indices (zero based):', *(pos for pos in range(len(chars)) if witness >> pos & 1))
    doubled, extra = local_basis([[2*entry for entry in col] for col in columns])
    need(divisions+len(chosen) == extra and [other for _, _, other in basis] == [other for _, _, other in doubled], 'index-two scaling saturation')
    need(not belongs([(sign >> 1) & 1 for sign in chars], []), 'empty unit span accepted a nontrivial character')
    print('PASS doubled period columns give the same saturated space; empty span rejects known cusp character')
    gamma = {115: 1, 138: 1, 143: 1, 198: 1, 273: 1, 91: -1, 165: 1 if control == '--wrong-cycle' else -1}
    need(not any(sum(coef*cycles[pos][col] for pos, coef in gamma.items()) for col in range(len(names))), 'cycle windings')
    need(sum(chars[pos] & 1 for pos in gamma) % 2 == 1, 'cycle character')
    print('PASS cycle c115+c138+c143+c198+c273-c91-c165: windings 0 for all', len(names), 'orbit products; character of kernel <-1,187> = -1')


if __name__ == '__main__':
    main()
