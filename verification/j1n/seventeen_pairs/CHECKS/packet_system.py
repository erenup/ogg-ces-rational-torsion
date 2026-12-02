from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path


HERE = Path(__file__).resolve().parent


DIVISOR_FILE = HERE / "representatives.tsv"
LEVEL = 18
PIVOTS = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 20)


EXPECTED_DIVISOR_DIGEST = "aa370488b5815318c38f1cb3b02e58773f246d93efe82ac4d8aa55a3fbd32590"
EXPECTED_CUSPS = (
    (0, 1), (0, 5), (0, 7), (1, 0), (1, 2), (1, 3), (1, 4), (1, 6),
    (1, 8), (1, 9), (1, 12), (1, 15), (2, 9), (4, 9), (5, 0), (7, 0),
)
EXPECTED_CANDIDATES = (
    "(0,1)", "(0,2)", "(1,0)", "(1,1)",
    "(1,2)", "(2,0)", "(2,1)", "(2,2)",
)
ORBIT_GROUPS = (
    ((1, 0),),
    ((0, 1), (0, 5), (0, 7)),
    ((1, 2), (1, 4), (1, 8)),
    ((1, 3),),
    ((1, 6),),
    ((1, 9),),
    ((1, 12),),
    ((1, 15),),
    ((2, 9),),
    ((4, 9),),
    ((5, 0),),
    ((7, 0),),
)
EXPECTED_DIVISOR = {
"(0,1)": (-72, 12, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0),
    "(0,2)": (-75, 12, 6, 3, 6, 6, 0, 6, 0, 0, 0, 0),
    "(1,0)": (-81, 12, 6, 5, 6, 8, 0, 8, 0, 0, 0, 0),
    "(1,1)": (-75, 12, 6, 2, 6, 8, 0, 5, 0, 0, 0, 0),
    "(1,2)": (-78, 12, 6, 8, 6, 8, 0, 2, 0, 0, 0, 0),
    "(2,0)": (-66, 12, 6, 1, 6, 1, 0, 4, 0, 0, 0, 0),
    "(2,1)": (-69, 12, 6, 7, 6, 1, 0, 1, 0, 0, 0, 0),
    "(2,2)": (-72, 12, 6, 4, 6, 1, 0, 7, 0, 0, 0, 0),
}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def signed(first, second, level):
    return min(
        (first % level, second % level),
        (-first % level, -second % level),
    )


def label(first, second, level):
    divisor = gcd(first, level)
    return min(
        (first % level, second % divisor),
        (-first % level, -second % divisor),
    )


def geometry(level):
    units = [unit for unit in range(1, level) if gcd(unit, level) == 1]
    points = [
        (first, second, label(first, second, level))
        for first in range(level)
        for second in range(level)
        if first or second
    ]
    labels = sorted({key for _, _, key in points})
    index = {key: position for position, key in enumerate(labels)}
    pairs = [(first, second, index[key]) for first, second, key in points]
    cosets = sorted({
        signed(first, second, level)
        for first, second, _ in pairs
        if gcd(first, second, level) == 1
    })
    ids = {key: position for position, key in enumerate(cosets)}
    mult = {
        unit: [
            index[label(pow(unit, -1, level) * first, unit * second, level)]
            for first, second in labels
        ]
        for unit in units
    }
    classes = {}
    contributions = []
    for first, second in cosets:
        if (first, second) in classes:
            continue
        position = len(contributions)
        for unit in units:
            classes[signed(unit * first, unit * second, level)] = (position, unit)
        top, other = next(
            (top, other)
            for top in range(level)
            for other in range(level)
            if (top * second - other * first) % level == 1
        )
        stabilizer = [0] * len(labels)
        translation = [0] * len(labels)
        for left, right, label_index in pairs:
            vertical = (left * top + right * first) % level
            horizontal = (left * other + right * second) % level
            stabilizer[label_index] -= 3 * (2 * vertical - level) * (2 * horizontal - level)
            translation[label_index] += level * level + 6 * vertical * (vertical - level)
        contributions.append((stabilizer, translation))
    reversal = [ids[signed(second, -first, level)] for first, second in cosets]
    translation_map = [ids[signed(first, first + second, level)] for first, second in cosets]
    rotation = [translation_map[position] for position in reversal]
    edges_s = []
    edges_t = []
    for pair in cosets:
        position, unit = classes[pair]
        stabilizer, translation = contributions[position]
        permutation = mult[unit]
        edges_s.append(tuple(stabilizer[label_index] for label_index in permutation))
        edges_t.append(tuple(translation[label_index] for label_index in permutation))
    edges_r = [
        tuple(left + right for left, right in zip(edges_s[position], edges_t[reversal[position]]))
        for position in range(len(cosets))
    ]
    need(
        all(
            tuple(left + right for left, right in zip(edges_s[position], edges_s[reversal[position]]))
            == (0,) * len(labels)
            for position in range(len(cosets))
        ),
        "S squared monodromy",
    )
    need(
        all(
            tuple(
                left + middle + right
                for left, middle, right in zip(
                    edges_r[position],
                    edges_r[rotation[position]],
                    edges_r[rotation[rotation[position]]],
                )
            )
            == (0,) * len(labels)
            for position in range(len(cosets))
        ),
        "R cubed monodromy",
    )
    adjacency = [[] for _ in cosets]
    edges = []
    for position in range(len(cosets)):
        for other, value, keep in (
            (reversal[position], edges_s[position], position < reversal[position]),
            (
                rotation[position],
                edges_r[position],
                position != max(position, rotation[position], rotation[rotation[position]]),
            ),
        ):
            if keep:
                edge_number = len(edges)
                edges.append((position, other, value))
                adjacency[position].append((other, value, edge_number))
                adjacency[other].append((position, tuple(-entry for entry in value), edge_number))
    root = ids[(0, 1)]
    weights = [None] * len(cosets)
    weights[root] = (0,) * len(labels)
    tree = set()
    queue = [root]
    while queue:
        start = queue.pop(0)
        for end, value, edge_number in adjacency[start]:
            if weights[end] is None:
                weights[end] = tuple(
                    left + right for left, right in zip(weights[start], value)
                )
                tree.add(edge_number)
                queue.append(end)
    need(len(tree) == len(cosets) - 1, "Schreier graph disconnected")
    cycles = [
        tuple(
            weights[start][position] + value[position] - weights[end][position]
            for position in range(len(labels))
        )
        for edge_number, (start, end, value) in enumerate(edges)
        if edge_number not in tree
    ]
    need(len(cycles) == 19, "wrong free-loop rank")
    cusp_vectors = {}
    seen = set()
    for position, (first, second) in enumerate(cosets):
        if position in seen:
            continue
        route = []
        current = position
        while current not in seen:
            route.append(current)
            seen.add(current)
            current = translation_map[current]
        divisor = gcd(first, level)
        top = 0 if divisor == 1 else pow(second, -1, divisor)
        key = min((top, first), (-top % divisor, -first % level))
        need(current == position and key not in cusp_vectors, "bad cusp route")
        need(
            all(edges_t[slot] == edges_t[position] for slot in route),
            "nonconstant cusp period",
        )
        cusp_vectors[key] = tuple(len(route) * entry for entry in edges_t[position])
    need(tuple(sorted(cusp_vectors)) == EXPECTED_CUSPS, "wrong cusp set")
    need(
        all(sum(column) == 0 for column in zip(*cusp_vectors.values())),
        "nonzero cusp degree",
    )
    return labels, cycles, cusp_vectors


def solve_square(matrix, vector):
    size = len(matrix)
    need(size and all(len(row) == size for row in matrix), "square solve shape")
    work = [
        [Fraction(value) for value in row] + [Fraction(target)]
        for row, target in zip(matrix, vector)
    ]
    for column in range(size):
        pivot = next((row for row in range(column, size) if work[row][column]), None)
        need(pivot is not None, "singular selected cusp lattice")
        work[column], work[pivot] = work[pivot], work[column]
        divisor = work[column][column]
        work[column] = [entry / divisor for entry in work[column]]
        for row in range(size):
            if row == column or not work[row][column]:
                continue
            factor = work[row][column]
            work[row] = [left - factor * right for left, right in zip(work[row], work[column])]
    return [work[row][-1] for row in range(size)]


def parse_tsv(path):
    lines = path.read_text(encoding="utf-8").splitlines()
    need(lines, "empty TSV: " + path.name)
    header = lines[0].split("\t")
    rows = []
    for line in lines[1:]:
        need(line and not line.startswith("#"), "blank TSV row: " + path.name)
        fields = line.split("\t")
        need(len(fields) == len(header), "wrong TSV width: " + path.name)
        rows.append(dict(zip(header, fields)))
    return header, rows


def read_representatives():
    header, rows = parse_tsv(DIVISOR_FILE)
    expected_header = ["candidate", "base"] + ["o%d" % index for index in range(1, 12)]
    need(header == expected_header, "representative divisor header")
    need(tuple(row["candidate"] for row in rows) == EXPECTED_CANDIDATES, "representative candidate order")
    result = {}
    for row in rows:
        values = tuple(int(row[field]) for field in header[1:])
        need(values == EXPECTED_DIVISOR[row["candidate"]], "changed representative divisor row")
        result[row["candidate"]] = values
    return result


def target_vector(values, cusps):
    result = {cusp: 0 for cusp in cusps}
    for orbit, coefficient in zip(ORBIT_GROUPS, values):
        for cusp in orbit:
            result[cusp] = coefficient
    return [result[cusp] for cusp in cusps]
