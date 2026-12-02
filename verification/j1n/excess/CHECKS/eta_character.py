from argparse import ArgumentParser
from collections import deque


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def multiply(left, right):
    upper, side, lower, bottom = left
    first, second, third, fourth = right
    return tuple(value % 12 for value in (upper*first+side*third, upper*second+side*fourth,
                                          lower*first+bottom*third, lower*second+bottom*fourth))


def run(mutation):
    identity = (1,0,0,1)
    generators = (((0,11,1,0),3 if mutation else -3), ((1,1,0,1),1))
    heights, queue = {identity:0}, deque([identity])
    while queue:
        origin = queue.popleft()
        for generator, shift in generators:
            target = multiply(origin,generator)
            value = (heights[origin]+shift) % 12
            if target not in heights:
                heights[target] = value
                queue.append(target)
            require(heights[target] == value, 'inconsistent eta character on a modular edge')
    require(len(heights)==1152 and heights[(11,0,0,11)]==6 and len(set(heights.values()))==12, 'wrong finite character or central value')
    print('1152 matrices mod 12, 2304 right edges: eta^2 codes S=-3, T=1 mod 12 factor through reduction. Image order 12; -I has code 6.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--mutate', action='store_true')
    try:
        run(parser.parse_args().mutate)
    except ValueError as error:
        raise SystemExit(f'REFUSED: {error}') from error
