#!/usr/bin/env python3
"""Mutation test: each checker, with one deliberate error injected in memory, must exit nonzero.
Usage: python3 -I mutation_test.py <directory containing the checkers>"""
import os
import subprocess
import sys

MUTANTS = [
    ("check_orbits.py", "size = phi(N // d) if variant == \"paper\" else phi(N // d) // 2",
     "size = phi(N // d) // 2"),
    ("check_orbits.py", "gmove = lambda v: (v[0], (r * v[1]) % N)", "gmove = lambda v: ((r * v[0]) % N, v[1])"),
    ("check_units.py", "return Fr(d, 2) * B(frac(Fr(x * g, d)))", "return Fr(d, 2) * B(frac(Fr(x * g, N)))"),
    ("check_units.py", "if t % 12 == 1 % 12 and (t - g * g) % N == 0", "if t % 12 == 1 % 12 and (t - g) % N == 0"),
    ("check_x1_49.py", "G49[\"cinf\"] == [7, 26183855453442042671]", "G49[\"cinf\"] == [7, 26183855453442042673]"),
    ("check_x1_49.py", "def order_Eg(N, x, y, g):\n    d = gcd(y, N)",
     "def order_Eg(N, x, y, g):\n    raise RuntimeError('injected')\n    d = gcd(y, N)"),
]


def main():
    base = sys.argv[1]
    bad = 0
    for fname, old, new in MUTANTS:
        src = open(os.path.join(base, fname)).read()
        if src.count(old) != 1:
            print("FAIL mutation anchor not found uniquely in %s" % fname)
            bad += 1
            continue
        code = src.replace(old, new)
        p = subprocess.run([sys.executable, "-I", "-c", code], capture_output=True, text=True)
        last = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""
        ok = p.returncode != 0 and last.startswith("RESULT: FAIL")
        print(("PASS " if ok else "FAIL ") + "mutant of %s exits %d: %s" % (fname, p.returncode, last))
        if not ok:
            bad += 1
    print("RESULT: PASS" if bad == 0 else "RESULT: FAIL")
    return 1 if bad else 0


if __name__ == "__main__":
    try:
        rc = main()
    except Exception as e:
        print("RESULT: FAIL (exception %s: %s)" % (type(e).__name__, e))
        rc = 1
    sys.exit(rc)
