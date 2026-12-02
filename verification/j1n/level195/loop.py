"""Exact loop certificate at 195, independent of the cycle basis of geometric.py.

The matrix M below lies in Gamma_H, H = <-1,187,181>: its lower left entry is divisible by 195, and its lower right
entry is 14 = -181 modulo 195, which lies in H but not in H' = <-1,187>. So the image of a path from z to Mz in the
upper half plane is a closed path gamma in Y_H(C), and the monodromy of X_{H'} -> X_H along gamma is -1. The script
writes M as a word in S and T and computes the windings along gamma of the 98 orbit products of geometric.py with
Brunault's formula for the Siegel functions g_b: for the row b transformed by the part of the word already read, the
letter S contributes -B_1(b_1)B_1(b_2), with B_1(0) = 0, and the letter T contributes B_2(b_1)/2. As in geometric.py,
these values are scaled by 12*195^2. It checks that all 98 windings vanish.
"""

from sys import argv


LEVEL = 195
MATRIX = ((506692876379, 156567976710), (-1879869533490, -580879232881))


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def subgroup(*generators):
    result = {1}
    while True:
        larger = result | {entry*generator % LEVEL for entry in result for generator in generators}
        if larger == result:
            return result
        result = larger


def orbits(group):
    rows = [(left, right) for left in range(LEVEL) for right in range(LEVEL) if left or right]
    label = {}
    count = 0
    for row in rows:
        if row in label:
            continue
        label[row] = count
        count += 1
        stack = [row]
        while stack:
            left, right = stack.pop()
            moves = [(left*pow(unit, -1, LEVEL) % LEVEL, right*unit % LEVEL) for unit in group]
            for move in moves + [(left, (left+right) % LEVEL)]:
                if move not in label:
                    label[move] = label[row]
                    stack.append(move)
    return label


def word(matrix):
    (a, b), (c, d) = matrix
    exponents = []
    while c:
        k = a//c
        exponents.append(k)
        a, b, c, d = c, d, k*c-a, k*d-b
    need(a == d and a in (1, -1), 'word')
    return exponents, a*b, a


def main():
    need(len(argv) <= 2, 'unknown control')
    control = argv[1] if len(argv) == 2 else None
    need(control in (None, '--wrong-matrix', '--companion-as-target'), 'unknown control')
    matrix = MATRIX
    if control == '--wrong-matrix':
        matrix = ((matrix[0][0], matrix[0][0]+matrix[0][1]), (matrix[1][0], matrix[1][0]+matrix[1][1]))
    (a, b), (c, d) = matrix
    group = subgroup(-1, 187, 181)
    kernel = subgroup(-1, 187**2, 181) if control == '--companion-as-target' else subgroup(-1, 187)
    need(len(group) == 16 and len(kernel) == 8 and kernel < group, 'groups')
    need(a*d-b*c == 1 and c % LEVEL == 0 and d % LEVEL in group, 'matrix in Gamma_H')
    need(d % LEVEL not in kernel, 'loop character')
    label = orbits(group)
    need(len(set(label.values())) == 98, 'orbit count')
    exponents, last, sign = word(matrix)
    bern = [LEVEL**2 + 6*value*(value-LEVEL) for value in range(LEVEL)]
    saw = [0] + [2*value-LEVEL for value in range(1, LEVEL)]
    windings = [0]*98
    for (left, right), index in label.items():
        total = 0
        for k in exponents:
            total += k*bern[left]
            right = (right+k*left) % LEVEL
            total -= 3*saw[left]*saw[right]
            left, right = right, -left % LEVEL
        total += last*bern[left]
        right = (right+last*left) % LEVEL
        need(label[left, right] == index, 'closed path')
        windings[index] += total
    product = ((1, 0), (0, 1))
    for k in exponents + [None]:
        letter = ((1, last), (0, 1)) if k is None else ((k, -1), (1, 0))
        product = tuple(tuple(sum(product[i][m]*letter[m][j] for m in range(2)) for j in range(2)) for i in range(2))
    need(product == tuple(tuple(sign*entry for entry in row) for row in matrix), 'word')
    need(not any(windings), 'loop windings')
    print(f'M = {[list(row) for row in matrix]} = [[{a % LEVEL}, {b % LEVEL}], [{c % LEVEL}, {d % LEVEL}]] mod {LEVEL}; '
          f'{d % LEVEL} lies in <-1,187,181> but not in <-1,187>')
    tail = f' T^{last}' if last else ''
    print(f'M = {"-" if sign < 0 else ""}(T^k1 S)(T^k2 S)...(T^k{len(exponents)} S){tail} with k1,...,k{len(exponents)} =', *exponents)
    print('PASS windings 0 for all', len(windings), 'orbit products along the loop from z to Mz; character of kernel <-1,187> = -1')


if __name__ == '__main__':
    main()
