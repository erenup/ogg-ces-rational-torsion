#!/usr/bin/env python3
"""Mutation test for deltaB_check.py: each mutation injects one mathematical error (or an exception)
into a copy of the checker; the mutated checker must exit with status 1 and print RESULT: FAIL.
Usage: python3 -I deltaB_mutation.py <directory containing deltaB_check.py>"""
import os
import subprocess
import sys
import tempfile

MUTATIONS = [
    ("orbit sizes", "exp = [phi(N // d)] * (phi(d) // 2)", "exp = [phi(N // d)] * (phi(d))"),
    ("trivial Galois action", "return (x, (ti * y) % N)", "return (x, y % N)"),
    ("exponent identity", "- Fr(g, 2) + Fr(N, 12) for g in G)", "- Fr(g, 2) + Fr(N, 24) for g in G)"),
    ("criterion modulus", "if isint != (s0 == 0 and s2 == 0):", "if isint != (s0 % 6 == 0 and s2 == 0):"),
    ("exponent at 49", "check(\"D3 sum_{g=1}^{24} 49 B(g/49)/2 = -2\", expo == -2)",
     "check(\"D3 sum_{g=1}^{24} 49 B(g/49)/2 = -2\", expo == -1)"),
    ("table entry", "52367710906884085342 == 2 * 26183855453442042671)",
     "52367710906884085342 == 3 * 26183855453442042671)"),
    ("rational cusps at 21", "only_inf and nrat == 6)", "only_inf and nrat == 7)"),
    ("Bernoulli polynomial", "return x * x - x + Fr(1, 6)", "return x * x - x + Fr(1, 12)"),
    ("exception", "def main():\n    partA()", "def main():\n    raise RuntimeError('injected')\n    partA()"),
]


def main():
    if len(sys.argv) != 2:
        print("usage: deltaB_mutation.py <dir>")
        return 1
    d = sys.argv[1]
    src_path = os.path.join(d, "deltaB_check.py")
    with open(src_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    bad = 0
    with tempfile.TemporaryDirectory(prefix="deltaB_mutation_") as temp_dir:
        for i, (name, old, new) in enumerate(MUTATIONS):
            if src.count(old) != 1:
                print("[FAIL] mutation %d (%s): pattern found %d times" % (i, name, src.count(old)))
                bad += 1
                continue
            mpath = os.path.join(temp_dir, "deltaB_mutant_%02d.py" % i)
            with open(mpath, "w", encoding="utf-8") as fh:
                fh.write(src.replace(old, new))
            r = subprocess.run([sys.executable, "-I", "-B", mpath], capture_output=True, text=True)
            last = r.stdout.strip().splitlines()[-1] if r.stdout.strip() else ""
            ok = (r.returncode == 1 and last.startswith("RESULT: FAIL"))
            print("[%s] mutation %d (%s): exit %d, %s" % ("ok  " if ok else "FAIL", i, name, r.returncode, last))
            if not ok:
                bad += 1
    if bad == 0:
        print("RESULT: PASS (all %d mutations detected)" % len(MUTATIONS))
        return 0
    print("RESULT: FAIL (%d mutations not detected)" % bad)
    return 1


if __name__ == "__main__":
    try:
        code = main()
    except Exception as exc:
        print("RESULT: FAIL (exception %s: %s)" % (type(exc).__name__, exc))
        code = 1
    sys.exit(code)
