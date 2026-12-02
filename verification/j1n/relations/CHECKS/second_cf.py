"""Compute the residue and sign presentation of the quotient."""

import argparse
import hashlib
import json
import runpy
from collections import deque
from itertools import product
from pathlib import Path



def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def all_subgroups(level):
    full_group, _ = diamonds(level, None)
    subgroup_bases = {(1,): ()}
    queue = deque([(1,)])
    while queue:
        subgroup = queue.popleft()
        for unit in full_group:
            if unit in subgroup:
                continue
            generated, basis = diamonds(level, subgroup_bases[subgroup] + (unit,))
            if generated not in subgroup_bases:
                subgroup_bases[generated] = basis
                queue.append(generated)
    require(set(subgroup_bases) == {
        diamonds(level, basis)[0] for basis in subgroup_bases.values()
    }, "subgroup reconstruction")
    return tuple(sorted((subgroup, subgroup_bases[subgroup])
                        for subgroup in subgroup_bases))


def proper_stabilizer_diamonds(level, subgroup):
    candidates = set()
    for shift in range(level):
        if shift * shift % level == 0:
            candidates.add(fold(1 + shift, level))
    return tuple(sorted(set(subgroup) & candidates))


class ArithmeticExcess:
    """Evaluate (CF.1)--(CF.12) using integer congruences only."""

    def __init__(self, level, supplied=None):
        require(level >= 5, "arithmetic presentation starts at N=5")
        self.level = level
        self.moment_modulus = gcd(level, 2) * level
        self.group, self.generators = diamonds(level, supplied)
        self.odd_lifts = {
            unit: unit if unit % 2 else unit + level
            for unit in self.group
        }
        require(all(gcd(lift, 2 * level) == 1
                    for lift in self.odd_lifts.values()), "odd lift")
        self.elliptics = elliptic_lifts(level, self.group)
        self.zero = (0, 0, 0)
        self.orbit_image = self._orbit_subgroup()
        self.cosets, self.representatives = self._quotient_cosets()
        self.accepted = set()
        self.before_inertia = set()
        self._evaluate()

    def plus(self, left, right):
        return (
            (left[0] + right[0]) % 12,
            (left[1] + right[1]) % self.moment_modulus,
            left[2] ^ right[2],
        )

    def floor_sign(self, unit, vector):
        lift = self.odd_lifts[unit]
        return sum((lift * label // self.level) * weight
                   for label, weight in vector) % 2

    def sign_mask(self, vector):
        return sum(self.floor_sign(unit, vector) << position
                   for position, unit in enumerate(self.generators))

    def _orbit_subgroup(self):
        records = set()
        for orbit in signed_orbits(self.level, self.group):
            records.add((
                len(orbit) % 12,
                sum(label * label for label in orbit) % self.moment_modulus,
                self.sign_mask(tuple((label, 1) for label in orbit)),
            ))
        subgroup = {self.zero}
        queue = deque([self.zero])
        while queue:
            current = queue.popleft()
            for record in records:
                following = self.plus(current, record)
                if following not in subgroup:
                    subgroup.add(following)
                    queue.append(following)
        return subgroup

    def _quotient_cosets(self):
        cosets = {}
        representatives = []
        for record in product(range(12), range(self.moment_modulus),
                              range(1 << len(self.generators))):
            if record in cosets:
                continue
            representatives.append(record)
            for relation in self.orbit_image:
                target = self.plus(record, relation)
                require(target not in cosets, "overlapping relation cosets")
                cosets[target] = record
        require(
            len(cosets) == 12 * self.moment_modulus * (1 << len(self.generators)),
            "ambient record cardinality",
        )
        require(representatives[0] == self.zero, "zero representative")
        return cosets, representatives

    def lift_moments(self, total, square):
        if self.level == 5:
            second = (square - total) * pow(3, -1, 5) % 5
            vector = ((1, total - second), (2, second))
        else:
            gap = square - total
            vector = ((1, total - 2 * gap), (2, 3 * gap), (3, -gap))
        require(sum(weight for _, weight in vector) == total,
                "total moment lift")
        require(sum(label * label * weight for label, weight in vector)
                % self.moment_modulus == square,
                "square moment lift")
        return vector

    def cocycle(self, vector, mask):
        signs = {1: 0}
        queue = deque([1])
        defects = {}
        for right in self.group:
            permuted = tuple((fold(right * label, self.level), weight)
                             for label, weight in vector)
            for left in self.group:
                defects[left, right] = (
                    self.floor_sign(left, permuted)
                    ^ self.floor_sign(left, vector)
                )
        while queue:
            right = queue.popleft()
            for position, left in enumerate(self.generators):
                following = fold(left * right, self.level)
                sign = (
                    ((mask >> position) & 1)
                    ^ signs[right]
                    ^ defects[left, right]
                )
                if following not in signs:
                    signs[following] = sign
                    queue.append(following)
                elif signs[following] != sign:
                    return None
        require(len(signs) == len(self.group), "generator propagation")
        if any(
            signs[fold(left * right, self.level)]
            != signs[left] ^ signs[right] ^ defects[left, right]
            for left, right in product(self.group, repeat=2)
        ):
            return None
        return signs

    def phases_trivial(self, vector, signs):
        for top, side, eta, _ in self.elliptics:
            numerator = sum(
                weight * (
                    self.level * eta
                    + 6 * top * side * label * label
                    - 6 * self.level * side * label
                    + 6 * self.level * (top * label // self.level)
                )
                for label, weight in vector
            )
            if (numerator - 6 * self.level
                    * signs[fold(top, self.level)]) % (12 * self.level):
                return False
        return True

    def _evaluate(self):
        for record in self.representatives:
            total, square, decoration = record
            if any((unit * unit - 1) * square % self.moment_modulus
                   for unit in self.group):
                continue
            vector = self.lift_moments(total, square)
            signs = self.cocycle(vector, decoration ^ self.sign_mask(vector))
            if signs is None:
                continue
            self.before_inertia.add(record)
            if self.phases_trivial(vector, signs):
                self.accepted.add(record)
        require(self.zero in self.accepted, "zero class")
        require(all(
            self._times(len(self.group), record) in self.orbit_image
            for record in self.accepted
        ), "degree annihilation")
        require(all(
            self.cosets[self.plus(left, right)] in self.accepted
            for left, right in product(self.accepted, repeat=2)
        ), "accepted closure")

    def _times(self, multiplier, record):
        return (
            multiplier * record[0] % 12,
            multiplier * record[1] % self.moment_modulus,
            record[2] if multiplier % 2 else 0,
        )

    def elementary_divisors(self):
        factors = []
        for prime, maximum_power in prime_powers(len(self.group)).items():
            sizes = [sum(
                self._times(prime ** depth, record) in self.orbit_image
                for record in self.accepted
            ) for depth in range(maximum_power + 1)]
            ranks = []
            for smaller, larger in zip(sizes, sizes[1:]):
                rank = 0
                while smaller < larger:
                    smaller *= prime
                    rank += 1
                require(smaller == larger, "primary sizes")
                ranks.append(rank)
            ranks.append(0)
            for depth, (old, new) in enumerate(zip(ranks, ranks[1:]), 1):
                require(old >= new, "primary ranks")
                factors.extend([prime ** depth] * (old - new))
        product_value = 1
        for factor in factors:
            product_value *= factor
        require(product_value == len(self.accepted), "Smith factors")
        return factors

    def proper_kernel_classes(self):
        proper = set()
        for mask in range(1 << len(self.generators)):
            signs = self.cocycle((), mask)
            if signs is None:
                continue
            if any(signs[unit] for unit in
                   proper_stabilizer_diamonds(self.level, self.group)):
                continue
            point = self.cosets[(0, 0, mask)]
            require(point in self.accepted, "proper class not accepted")
            proper.add(point)
        return tuple(sorted(proper))


def row(level, subgroup, basis):
    answer = ArithmeticExcess(level, basis)
    factors = answer.elementary_divisors()
    proper = answer.proper_kernel_classes() if factors else ()
    return {
        "level": level,
        "generators": list(basis),
        "deck_order": len(subgroup),
        "quotient": factors,
        "accepted": [list(record) for record in sorted(answer.accepted)],
        "proper_pullback_kernel": [list(record) for record in proper],
    }


def sweep(limit):
    require(5 <= limit <= 400, "survey bound")
    rows = []
    subgroup_instances = 0
    for level in range(5, limit + 1):
        subgroups = all_subgroups(level)
        subgroup_instances += len(subgroups)
        for subgroup, basis in subgroups:
            result = row(level, subgroup, basis)
            if result["quotient"]:
                rows.append(result)
    return {
        "bound": limit,
        "subgroup_instances": subgroup_instances,
        "nonzero_rows": rows,
    }


def canonical_text(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n"


def table_digest(table):
    return hashlib.sha256(canonical_text(table).encode()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=400)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--controls", action="store_true")
    arguments = parser.parse_args()
    expected = json.loads(arguments.verify.read_text()) if arguments.verify else None
    table = sweep(arguments.limit)
    digest = table_digest(table)
    if arguments.verify:
        require(expected == table, "stored arithmetic table differs")
        print(f"verified={arguments.verify} sha256={digest}")
        return
    if arguments.controls:
        require(table["bound"] == 400, "control bound")
        require(table["subgroup_instances"] == 4442, "control subgroup count")
        require(len(table["nonzero_rows"]) == 67, "control nonzero count")
        first_two = [
            (row["level"], row["generators"], row["quotient"])
            for row in table["nonzero_rows"][:2]
        ]
        require(first_two == [
            (80, [3, 13], [2]),
            (85, [2], [2]),
        ], "least rows")
        print(f"controls passed sha256={digest}")
        return
    text = canonical_text(table)
    if arguments.output:
        arguments.output.write_text(text)
        print(f"sha256={digest} output={arguments.output}")
    else:
        print(text, end="")
        print(f"sha256={digest}")


try:
    BASE = runpy.run_path(Path(__file__).with_name("second_jhf.py"))
    diamonds = BASE["diamonds"]
    elliptic_lifts = BASE["elliptic_lifts"]
    fold = BASE["fold"]
    gcd = BASE["gcd"]
    prime_powers = BASE["prime_powers"]
    signed_orbits = BASE["signed_orbits"]
    if __name__ == '__main__':
        main()
except (OSError, ValueError) as error:
    if __name__ != '__main__':
        raise
    reason = 'unreadable checker input' if isinstance(error, OSError) else str(error)
    print(f'CONTROLLED REFUSAL: {reason}')
    raise SystemExit(1)
