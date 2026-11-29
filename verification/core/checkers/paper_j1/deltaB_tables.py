#!/usr/bin/env python3
"""Checks the table entries and quotations used in Remark 14.10(1) and in the introduction against
text copies of [Yang2] and [DEHMZ]. Standard library only, no assert, fails closed.
Usage: python3 -I deltaB_tables.py <yang2_excerpt.txt> <dehmz_excerpt.txt>"""
import re
import sys

POS = []
NEG = []


def check(name, cond):
    POS.append((name, bool(cond)))


def control(name, cond):
    NEG.append((name, bool(cond)))


def norm(s):
    return re.sub(r"\s+", " ", s)


def main():
    if len(sys.argv) != 3:
        print("usage: deltaB_tables.py <yang2_excerpt.txt> <dehmz_excerpt.txt>")
        return 1
    with open(sys.argv[1], "r", encoding="utf-8", errors="replace") as fh:
        y = fh.read()
    with open(sys.argv[2], "r", encoding="utf-8", errors="replace") as fh:
        z = fh.read()
    yl = y.splitlines()
    zn = norm(z)
    yn = norm(y)

    def yang_row(N):
        rows = [l for l in yl if re.match(r"^\s*%d\s+\d+\s+" % N, l)]
        return rows

    r21 = yang_row(21)
    check("Y1 [Yang2, Table 1] row 21: class number 2 . 7 . 13, cyclic",
          len(r21) == 1 and re.search(r"2\s*·\s*7\s*·\s*13\s+cyclic\s*$", r21[0]) is not None)
    r20 = yang_row(20)
    check("Y2 [Yang2, Table 1] row 20: class number 2^2 . 5 (printed 22 . 5), cyclic",
          len(r20) == 1 and re.search(r"22\s*·\s*5\s+cyclic\s*$", r20[0]) is not None)
    r25 = yang_row(25)
    check("Y3 [Yang2, Table 1] row 25: 5 . 71 . 641, cyclic",
          len(r25) == 1 and re.search(r"5\s*·\s*71\s*·\s*641\s+cyclic\s*$", r25[0]) is not None)
    r49 = yang_row(49)
    check("Y4 [Yang2, Table 1] row 49: 7^3 . 113 . 2437 . 1940454849859, [7, 26183855453442042671]",
          len(r49) == 1 and "113 · 2437 · 1940454849859" in r49[0] and "[7, 26183855453442042671]" in r49[0])
    check("Y5 [Yang2, Section 1] question (1) as quoted",
          "(1) Is C1∞ (N ) the full rational torsion subgroup of J1 (N ) when the ∞-cusps are the only cusps "
          "whose images in J1 (N ) are rational over Q?" in yn)
    check("Y6 [Yang2, Proposition 3] = [Yang, Lemma 2]: order (c,N) B2(ag/(c,N))/2 at a cusp a/c",
          "Proposition 3 ([30, Lemma 2]). The order of the function Eg at a cusp a/c of" in yn
          and "is (c, N )B2 (ag/(c, N ))/2" in yn)
    check("Y7 [Yang2, Proposition 2] = [Yang, Corollary 3]; odd N reduction to sum g^2 e_g = 0 mod N",
          "Proposition 2 ([30, Corollary 3])" in yn and "for the cases where N is a positive odd integer" in yn)
    check("Y8 [Yang2, Proposition 1] = [Yang, Corollary 2]: E_{g+N} = E_{-g} = -E_g",
          "Proposition 1 ([30, Corollary 2])" in yn and "Eg+N = E−g = −Eg" in yn)

    check("Z1 [DEHMZ, Table 2]: 21 -> [364]", re.search(r"(^|\s)21\s+\[364\]", z) is not None)
    check("Z2 [DEHMZ, Table 2]: 20 -> [60]", re.search(r"(^|\s)20\s+\[60\]", z) is not None)
    check("Z3 [DEHMZ, Table 2]: 25 -> [227555]", re.search(r"(^|\s)25\s+\[227555\]", z) is not None)
    check("Z4 [DEHMZ, Table 2]: 49 -> [7,52367710906884085342]",
          re.search(r"(^|\s)49\s+\[7,52367710906884085342\]", z) is not None)
    check("Z5 [DEHMZ, Remark 4.20]: X1(20): infinity-cusps give [20], J1(20)(Q) = [60]; similar for X1(21)",
          "Remark 4.20." in zn and "the ∞-cusps on X1 (20) generate a subgroup isomorphic to [20]" in zn
          and "J1 (20)(Q) is cuspidal and isomorphic to [60]" in zn
          and "A similar situation occurs for X1 (21)" in zn)
    check("Z6 [DEHMZ, 6.2]: J1(21)(Q) cyclic of order 364; rational cusps generate the subgroup of order 364/2; "
          "6 rational cusps",
          "J1 (21)(Q) is cyclic of order 364" in zn
          and "Differences of the rational cusps only generate the subgroup of order 364/2" in zn
          and "the 6 rational cusps" in zn)
    check("Z7 [DEHMZ, Theorem 4.13] for N <= 55, N != 54; [DEHMZ, Conjecture 4.15] for every N",
          "Theorem 4.13. Let N ≤ 55" in zn and "Conjecture 4.15. For any integer N , we have that" in zn)
    check("Z8 [DEHMZ, Definitions 4.7, 4.8]: Cl^c_Q = Div^{0,c}_Q / principal",
          "Definition 4.7." in zn and "Definition 4.8." in zn and "Gal(Q/Q)-orbits of cusps" in zn)
    control("Z9 [DEHMZ, Table 2]: 21 -> [182]", re.search(r"(^|\s)21\s+\[182\]", z) is not None)
    control("Y9 [Yang2, Table 1] row 21 has class number 364",
            len(r21) == 1 and "364" in r21[0])

    bad = 0
    for name, ok in POS:
        print("[%s] %s" % ("ok  " if ok else "FAIL", name))
        if not ok:
            bad += 1
    for name, val in NEG:
        print("[%s] negative control rejected: %s" % ("ok  " if not val else "FAIL", name))
        if val:
            bad += 1
    if bad == 0:
        print("RESULT: PASS (%d checks, %d negative controls)" % (len(POS), len(NEG)))
        return 0
    print("RESULT: FAIL (%d failures)" % bad)
    return 1


if __name__ == "__main__":
    try:
        code = main()
    except Exception as exc:
        print("RESULT: FAIL (exception %s: %s)" % (type(exc).__name__, exc))
        code = 1
    sys.exit(code)
