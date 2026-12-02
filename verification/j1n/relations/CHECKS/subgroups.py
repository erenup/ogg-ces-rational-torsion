"""Independent structural checks for the bounded subgroup table."""

import argparse
import json
from collections import deque
from math import gcd
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def fold(value, level):
    return min(value % level, -value % level)


def units(level):
    return tuple(sorted(fold(value, level) for value in range(level) if gcd(value, level) == 1))


def closure(level, generators):
    subgroup = {1}
    changed = True
    while changed:
        changed = False
        for left in tuple(subgroup):
            for right in tuple(generators) + tuple(subgroup):
                value = fold(left * right, level)
                if value not in subgroup:
                    subgroup.add(value)
                    changed = True
        for value in tuple(subgroup):
            if fold(-value, level) not in subgroup:
                subgroup.add(fold(-value, level))
                changed = True
    require(all(fold(left * right, level) in subgroup for left in subgroup for right in subgroup),
            "closure is not a subgroup")
    return tuple(sorted(subgroup))


def enumerate_subgroups(level):
    full = units(level)
    found = {(1,)}
    queue = deque([(1,)])
    while queue:
        subgroup = queue.popleft()
        for value in full:
            if value in subgroup:
                continue
            newer = closure(level, subgroup + (value,))
            if newer not in found:
                found.add(newer)
                queue.append(newer)
    return tuple(sorted(found))


def mixed_group(level, divisor):
    return tuple(sorted(fold(value, level) for value in range(level)
                        if gcd(value, level) == 1 and
                        value % divisor in (1 % divisor, (-1) % divisor)))


def product(factors):
    answer = 1
    for factor in factors:
        answer *= factor
    return answer


def validate(table):
    require(table["bound"] == 200 and table["levels"] == [5, 200], "bound metadata")
    require(table["subgroup_instances"] == 1494, "subgroup count metadata")
    require(table["mixed_candidates"] == 1090 and not table["mixed_nonzero"],
            "mixed scan metadata")
    rows = table["rows"]
    keys = set()
    for row in rows:
        key = (row["level"], tuple(row["deck_group"]))
        require(key not in keys, "duplicate table row")
        keys.add(key)
        require(tuple(row["deck_group"]) in enumerate_subgroups(row["level"]),
                "row deck group is not an enumerated subgroup")
        require(closure(row["level"], tuple(row["generators"])) == tuple(row["deck_group"]),
                "row generators do not generate its deck group")
        require(len(row["classes"]) == product(row["quotient"]), "class count")
        require([0, 0, 0] in [record["class"] for record in row["classes"]],
                "missing zero class")
        marked = {tuple(record["class"]) for record in row["classes"]
                  if record["proper_pullback_kernel"]}
        require(marked == {tuple(point) for point in row["proper_kernel_classes"]},
                "proper-kernel metadata")
    all_subgroups = sum(len(enumerate_subgroups(level)) for level in range(5, 201))
    require(all_subgroups == table["subgroup_instances"], "independent subgroup total")
    for level in range(5, 201):
        for divisor in range(1, level + 1):
            if level % divisor:
                continue
            mixed = (level, mixed_group(level, divisor))
            require(mixed not in keys, "nonzero mixed row")
    return "independent checks passed"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--table", type=Path, required=True)
    parser.add_argument("--controls", action="store_true")
    arguments = parser.parse_args()
    table = json.loads(arguments.table.read_text())
    print(validate(table))
    if arguments.controls:
        mutated = json.loads(json.dumps(table))
        mutated["subgroup_instances"] += 1
        try:
            validate(mutated)
        except ValueError:
            print("mutated table rejected")
        else:
            raise ValueError("mutated table accepted")


try:
    if __name__ == '__main__':
        main()
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
