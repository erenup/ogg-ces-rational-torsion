"""Exact bounded table for the nonzero relative open Picard quotients."""

import argparse
import hashlib
import json
import runpy
from collections import deque
from pathlib import Path



def all_subgroups(level):
    full, _ = diamonds(level, None)
    subgroups = {(1,): ()}
    queue = deque([(1,)])
    while queue:
        group = queue.popleft()
        for unit in full:
            if unit in group:
                continue
            newer, basis = diamonds(level, subgroups[group] + (unit,))
            if newer not in subgroups:
                subgroups[newer] = basis
                queue.append(newer)
    require(set(subgroups) == {diamonds(level, basis)[0] for basis in subgroups.values()},
            "subgroup basis reconstruction")
    return tuple(sorted((group, subgroups[group]) for group in subgroups))


def proper_stabilizer_diamonds(level, group):
    """Effective parabolic diamonds fold(1+x) with x^2=0 modulo level."""
    candidates = set()
    for x in range(level):
        if x * x % level == 0:
            candidates.add(fold(1 + x, level))
    return tuple(sorted(set(group) & candidates))


def proper_kernel_classes(answer):
    """Return accepted classes represented by proper Jacobian pullback kernels."""
    classes = set()
    for mask in range(1 << len(answer.generators)):
        signs = answer.cocycle((), mask)
        if signs is None:
            continue
        if any(signs[unit] for unit in proper_stabilizer_diamonds(answer.level, answer.group)):
            continue
        point = answer.cosets[(0, 0, mask)]
        if point not in answer.accepted:
            continue
        classes.add(point)
    return tuple(sorted(classes))


def class_record(point, proper_classes):
    return {
        "class": list(point),
        "proper_pullback_kernel": point in proper_classes,
    }


def quotient_label(factors):
    if not factors:
        return "0"
    return " direct ".join(f"Z/{factor}Z" for factor in factors)


def row(level, group, basis):
    answer = RelativePicard(level, basis)
    factors = answer.elementary_divisors()
    require(factors, "nonzero row requested for a zero quotient")
    proper = proper_kernel_classes(answer)
    records = [class_record(point, proper) for point in sorted(answer.accepted)]
    require(any(record["proper_pullback_kernel"] for record in records) == bool(proper),
            "proper-kernel record mismatch")
    require(len(records) == len(answer.accepted), "accepted class coverage")
    return {
        "level": level,
        "generators": list(basis),
        "deck_group": list(group),
        "quotient": factors,
        "quotient_label": quotient_label(factors),
        "classes": records,
        "proper_kernel_classes": [list(point) for point in proper],
    }


def sweep(limit):
    require(5 <= limit <= 200, "bound must lie between 5 and 200")
    rows = []
    subgroup_count = 0
    for level in range(5, limit + 1):
        subgroups = all_subgroups(level)
        subgroup_count += len(subgroups)
        for group, basis in subgroups:
            answer = RelativePicard(level, basis)
            if answer.elementary_divisors():
                rows.append(row(level, group, basis))
    nonzero = {(row["level"], tuple(row["deck_group"])): row for row in rows}
    mixed_candidates = 0
    mixed_nonzero = []
    for level in range(5, limit + 1):
        for divisor in range(1, level + 1):
            if level % divisor:
                continue
            mixed_candidates += 1
            mixed_group = tuple(sorted({fold(unit, level) for unit in range(level)
                                        if gcd(unit, level) == 1 and
                                        (unit % divisor in (1 % divisor, (-1) % divisor))}))
            key = (level, mixed_group)
            if key in nonzero:
                mixed_nonzero.append({"level": level, "B": divisor,
                                      "generators": nonzero[key]["generators"]})
    return {
        "bound": limit,
        "levels": [5, limit],
        "subgroup_instances": subgroup_count,
        "mixed_candidates": mixed_candidates,
        "mixed_nonzero": mixed_nonzero,
        "rows": rows,
    }


def canonical_text(table):
    return json.dumps(table, sort_keys=True, separators=(",", ":")) + "\n"


def verify_text(text, expected):
    try:
        actual = json.loads(text)
    except (TypeError, ValueError) as error:
        raise ValueError(f"invalid table JSON: {error}")
    require(canonical_text(actual) == canonical_text(expected),
            "stored table differs from exact recomputation")


def controls():
    table = sweep(40)
    require(table["subgroup_instances"] > 0, "control sweep empty")
    require(not table["rows"], "unexpected nonzero row below 40")
    require(not table["mixed_nonzero"], "unexpected mixed row below 40")
    example = RelativePicard(195, (187, 181))
    require(example.elementary_divisors() == [2], "195 calibration quotient")
    require(proper_kernel_classes(example) == (example.zero, example.cosets[(0, 0, 2)]),
            "195 calibration proper class")
    cubic = RelativePicard(133, (23,))
    require(cubic.elementary_divisors() == [3], "133 calibration quotient")
    require(proper_kernel_classes(cubic) == (cubic.zero,),
            "133 cubic is not a proper character")
    mutated = json.loads(canonical_text(table))
    mutated["subgroup_instances"] += 1
    try:
        verify_text(canonical_text(mutated), table)
    except ValueError as error:
        require(str(error) == 'stored table differs from exact recomputation', 'unexpected refusal')
    else:
        raise ValueError("mutated table was accepted")
    return "REJECT mutated subgroup count: stored table differs from exact recomputation\ncontrols passed"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=200)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    arguments = parser.parse_args()
    require(sum(map(bool, (arguments.verify, arguments.output, arguments.controls, arguments.mutate))) <= 1,
            'choose only one table operation')
    if arguments.controls:
        print(controls())
        return
    supplied = arguments.verify.read_text() if arguments.verify else None
    table = sweep(arguments.limit)
    if arguments.verify:
        verify_text(supplied, table)
        print(f"verified={arguments.verify}")
        return
    if arguments.mutate:
        require(table["rows"], "mutation needs a nonzero row")
        expected = canonical_text(table)
        table["rows"][0]["quotient"][0] += 1
        verify_text(expected, table)
        raise ValueError('accepted altered quotient')
    text = canonical_text(table)
    digest = hashlib.sha256(text.encode()).hexdigest()
    if arguments.output:
        arguments.output.write_text(text)
        print(f"sha256={digest} output={arguments.output}")
    else:
        print(text, end="")
        print(f"sha256={digest}")


try:
    BASE = runpy.run_path(Path(__file__).with_name("formula.py"))
    RelativePicard = BASE["RelativePicard"]
    diamonds = BASE["diamonds"]
    fold = BASE["fold"]
    gcd = BASE["gcd"]
    require = BASE["require"]
    if __name__ == '__main__':
        main()
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
