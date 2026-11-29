#!/usr/bin/env python3
"""Exact checks for Lemma 14.6 (lem:ppunits, sec_j1pp.tex lines 132-149) and the facts it uses:
the order formula (eq:pporder, line 109), the lattice Lambda_N (eq:ppLambda, line 104), the q-exponent
identity (line 146) and the rank count via eq:pporbits (line 139).

Independent derivation of eq:pporder used here (not the text's citation): for gamma in SL_2(Z) with first
column (x, y), write diag(N,1) gamma = gamma' (A B; 0 D) with gamma' in SL_2(Z), A = gcd(N, y), D = N/A.
Up to a constant, E_g = g_{(g/N, 0)}(N z) (Siegel function), and g_a o gamma' = const * g_{a gamma'};
the q_w-order of g_{(a1,a2)} is B(<a1>)/2 for (a1,a2) not in Z^2, and q_w = const * q^{A/D}.  With the width
h of the cusp (computed by brute force), the order in the local parameter q^{1/h} is h (A/D) B(<a1>)/2.
The checker computes this for every cusp and every g and compares it with (d/2) B({x g/d}).

Standard library only; no assert statements; output identical under -O.
"""
import sys
from fractions import Fraction as Fr
from math import gcd

FAILURES = []
NCHECKS = [0]


def check(name, cond):
    NCHECKS[0] += 1
    ok = bool(cond)
    print(("PASS " if ok else "FAIL ") + name)
    if not ok:
        FAILURES.append(name)


def B(x):
    return x * x - x + Fr(1, 6)


def frac(x):
    return x - (x.numerator // x.denominator)


def xgcd(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def prime_power(N):
    p = 2
    while N % p:
        p += 1
    a, M = 0, N
    while M % p == 0:
        M //= p
        a += 1
    return p, a


def primitive_root(N):
    ph = phi(N)
    for r in range(2, N):
        if gcd(r, N) == 1:
            k, t = 1, r
            while t != 1:
                t = (t * r) % N
                k += 1
            if k == ph:
                return r
    return None


class UF:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, i):
        while self.p[i] != i:
            self.p[i] = self.p[self.p[i]]
            i = self.p[i]
        return i

    def union(self, i, j):
        a, b = self.find(i), self.find(j)
        if a != b:
            self.p[max(a, b)] = min(a, b)


def cusps_and_orbits(N):
    vecs = [(x, y) for x in range(N) for y in range(N) if gcd(gcd(x, y), N) == 1]
    idx = {v: i for i, v in enumerate(vecs)}
    uf = UF(len(vecs))
    for i, (x, y) in enumerate(vecs):
        uf.union(i, idx[((x + y) % N, y)])
        uf.union(i, idx[((-x) % N, (-y) % N)])
    cl = {}
    for i, v in enumerate(vecs):
        cl.setdefault(uf.find(i), []).append(v)
    classes = [sorted(c) for _, c in sorted(cl.items())]
    cls_of = {v: ci for ci, c in enumerate(classes) for v in c}
    r = primitive_root(N)
    uf2 = UF(len(classes))
    for ci, c in enumerate(classes):
        x, y = c[0]
        uf2.union(ci, cls_of[(x, (r * y) % N)])
    orb = {}
    for ci in range(len(classes)):
        orb.setdefault(uf2.find(ci), []).append(ci)
    return classes, cls_of, [o for _, o in sorted(orb.items())]


def lift(N, x, y):
    for t in range(0, 50):
        for s in range(0, 50):
            X, Y = x + N * s, y + N * t
            if Y != 0 and gcd(X, Y) == 1:
                return X, Y
    return None


def sl2_with_first_column(a, c):
    g, s, t = xgcd(a, c)  # s a + t c = g = +-1
    if g == -1:
        s, t = -s, -t
    # matrix (a b; c d) with a d - b c = 1: take d = s, b = -t
    return (a, -t, c, s)


def width(N, X, Y):
    plus = minus = None
    for h in range(1, N + 1):
        a11, a12, a21, a22 = 1 - h * X * Y, h * X * X, -h * Y * Y, 1 + h * X * Y
        if plus is None and a21 % N == 0 and (a11 - 1) % N == 0 and (a22 - 1) % N == 0:
            plus = h
        if minus is None and a21 % N == 0 and (a11 + 1) % N == 0 and (a22 + 1) % N == 0:
            minus = h
    return plus, minus


def siegel_order(N, X, Y, g, h):
    a, b, c, d = sl2_with_first_column(X, Y)
    if a * d - b * c != 1:
        return None
    M = (N * a, N * b, c, d)
    A0 = gcd(N * a, c)
    a1, c1 = (N * a) // A0, c // A0
    p1, q1, r1, s1 = sl2_with_first_column(a1, c1)
    # gamma'^{-1} = (s1 -q1; -r1 p1); T = gamma'^{-1} M
    t11 = s1 * M[0] - q1 * M[2]
    t12 = s1 * M[1] - q1 * M[3]
    t21 = -r1 * M[0] + p1 * M[2]
    t22 = -r1 * M[1] + p1 * M[3]
    if t21 != 0 or t11 * t22 != N or t11 <= 0:
        return None
    al1 = Fr(g * p1, N)
    al2 = Fr(g * q1, N)
    if al1.denominator == 1 and al2.denominator == 1:
        return None
    return h * Fr(t11, t22) * B(frac(al1)) / 2


def paper_order(N, x, y, g):
    d = gcd(y, N)
    return Fr(d, 2) * B(frac(Fr(x * g, d)))


def lam_basis(N):
    n = (N - 1) // 2
    M = 12 * N
    w = []
    for g in range(1, n + 1):
        c = next(t for t in range(M) if t % 12 == 1 % 12 and (t - g * g) % N == 0)
        w.append(c)
    basis = []
    for gi in range(1, n):
        v = [0] * n
        v[gi] = 1
        v[0] = -w[gi]
        basis.append(v)
    v = [0] * n
    v[0] = M
    basis.append(v)
    return basis


def in_lambda(N, m):
    n = len(m)
    return sum(m) % 12 == 0 and sum((g + 1) ** 2 * m[g] for g in range(n)) % N == 0


def q_exponent(N, m):
    return sum(m[g - 1] * Fr(N, 2) * B(Fr(g, N)) for g in range(1, len(m) + 1))


def bareiss_det(Mat):
    A = [row[:] for row in Mat]
    n = len(A)
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def lcg(seed):
    s = seed
    while True:
        s = (6364136223846793005 * s + 1442695040888963407) % (1 << 64)
        yield s >> 33


def laurent_E(N, g, prec):
    """E_g as (sign, exponent of q (Fraction), sorted list of positive factor exponents <= prec)."""
    e = Fr(N, 2) * B(Fr(g, N))
    sign, pos = 1, []
    n = 1
    while True:
        k1, k2 = (n - 1) * N + g, n * N - g
        if min(k1, k2) > prec and k1 > 0 and k2 > 0:
            break
        for k in (k1, k2):
            if k < 0:
                sign, e = -sign, e + k
                pos.append(-k)
            elif k > 0:
                pos.append(k)
        n += 1
    return sign, e, sorted(k for k in pos if k <= prec)


def run_level(N):
    tag = "N=%d" % N
    p, a = prime_power(N)
    n = (N - 1) // 2
    classes, cls_of, orbs = cusps_and_orbits(N)
    reps = [c[0] for c in classes]
    # widths
    wok, lifts, widths = True, [], []
    for (x, y) in reps:
        X, Y = lift(N, x, y)
        hp, hm = width(N, X, Y)
        lifts.append((X, Y))
        widths.append(hp)
        if hp != N // gcd(y, N) or hm is not None:
            wok = False
    check(tag + ": every cusp is regular of width N/gcd(y,N)", wok)
    # Siegel-derived order vs eq:pporder
    sok = True
    table = {}
    for ci, (x, y) in enumerate(reps):
        X, Y = lifts[ci]
        for g in range(1, n + 1):
            o1 = siegel_order(N, X, Y, g, widths[ci])
            o2 = paper_order(N, x, y, g)
            table[(ci, g)] = o2
            if o1 is None or o1 != o2:
                sok = False
    check(tag + ": eq:pporder agrees with the Siegel-function derivation at all %d cusps, all g" % len(reps), sok)
    # independence of the representative within the class
    rep_ok = all(paper_order(N, v[0], v[1], g) == table[(ci, g)]
                 for ci, c in enumerate(classes) for v in c for g in range(1, n + 1))
    check(tag + ": eq:pporder depends only on the cusp class", rep_ok)
    # degree zero of E_g
    deg_ok = all(sum(table[(ci, g)] for ci in range(len(reps))) == 0 for g in range(1, n + 1))
    check(tag + ": sum over all cusps of ord(E_g) is 0 for every g", deg_ok)
    c01 = cls_of[(0, 1)]
    check(tag + ": ord_[0,1](E_g) = 1/12 for every g (used at sec_j1pp.tex:144)",
          all(table[(c01, g)] == Fr(1, 12) for g in range(1, n + 1)))
    # q-exponent identity of line 146
    check(tag + ": N B(g/N)/2 = g^2/(2N) - g/2 + N/12 for 0<g<N",
          all(Fr(N, 2) * B(Fr(g, N)) == Fr(g * g, 2 * N) - Fr(g, 2) + Fr(N, 12) for g in range(1, N)))
    # E_g's q-exponent is N B(g/N)/2 only for 0<g<N; E_{g+N} = E_{-g} = -E_g as formal products
    prec = 3 * N
    eid = True
    for g in range(1, N):
        s0, e0, f0 = laurent_E(N, g, prec)
        s1, e1, f1 = laurent_E(N, g + N, prec)
        s2, e2, f2 = laurent_E(N, -g, prec)
        if not (s0 == 1 and e0 == Fr(N, 2) * B(Fr(g, N)) and (s1, e1, f1) == (-1, e0, f0) and (s2, e2, f2) == (-1, e0, f0)):
            eid = False
    check(tag + ": E_{g+N} = E_{-g} = -E_g (formal products, factors up to q^%d)" % prec, eid)
    # Lambda_N
    basis = lam_basis(N)
    check(tag + ": explicit basis of Lambda_N lies in Lambda_N and has index 12N",
          all(in_lambda(N, v) for v in basis) and abs(bareiss_det(basis)) == 12 * N)
    # divisors of u_m for the basis: integral, constant on G_Q-orbits, degree 0, integer q-exponent
    int_ok = orb_ok = expo_ok = True
    orb_rows = []
    for v in basis:
        ords = [sum(v[g - 1] * table[(ci, g)] for g in range(1, n + 1)) for ci in range(len(reps))]
        if any(o.denominator != 1 for o in ords) or sum(ords) != 0:
            int_ok = False
        row = []
        for o in orbs:
            vals = {ords[ci] for ci in o}
            if len(vals) != 1:
                orb_ok = False
            row.append(ords[o[0]])
        orb_rows.append(row)
        if q_exponent(N, v).denominator != 1 or q_exponent(N, v) != ords[cls_of[(1, 0)]]:
            expo_ok = False
    check(tag + ": div(u_m), m in Lambda_N, is integral of degree 0 at every cusp", int_ok)
    check(tag + ": div(u_m) is constant on G_Q-orbits (G_Q-stable)", orb_ok)
    check(tag + ": q-exponent of u_m is an integer and equals ord_oo(u_m)", expo_ok)
    # rank of m -> div(u_m): delete the column of the orbit of oo
    io = next(i for i, o in enumerate(orbs) if cls_of[(1, 0)] in o)
    sq = [[int(r[j]) for j in range(len(orbs)) if j != io] for r in orb_rows]
    det = bareiss_det(sq)
    check(tag + ": m -> div(u_m) is injective on Lambda_N; rank (N-1)/2 = #orbits - 1 = %d" % n,
          det != 0 and len(orbs) - 1 == n and len(sq) == n and len(sq[0]) == n)
    # the two necessary conditions in the proof recover Lambda_N exactly
    gen = lcg(1000 + N)
    eq_ok, tested = True, 0
    while tested < 3000:
        m = [int(next(gen) % 61) - 30 for _ in range(n)]
        m[0] -= sum(m) % 12  # force 12 | sum m
        b_int = q_exponent(N, m).denominator == 1
        s2 = sum((g + 1) ** 2 * m[g] for g in range(n)) % N == 0
        if b_int != s2:
            eq_ok = False
        tested += 1
    check(tag + ": for 12 | sum m: (q-exponent of u_m integral) <=> (N | sum g^2 m_g), 3000 vectors", eq_ok)
    # without forcing 12 | sum m: integrality of the q-exponent alone is equivalent to m in Lambda_N
    gen = lcg(5000 + N)
    alone_ok, hits = True, 0
    for _ in range(3000):
        m = [int(next(gen) % 61) - 30 for _ in range(n)]
        if (q_exponent(N, m).denominator == 1) != in_lambda(N, m):
            alone_ok = False
        hits += in_lambda(N, m)
    for v in basis:
        if q_exponent(N, v).denominator != 1:
            alone_ok = False
    m = [0] * n
    m[0] = 12
    if q_exponent(N, m).denominator == 1:
        alone_ok = False
    check(tag + ": integral q-exponent alone <=> m in Lambda_N (3000 vectors + basis + 12e_1)", alone_ok)
    return True


def negative_controls():
    print("-- negative controls (each must be detected) --")
    N = 25
    n = 12
    classes, cls_of, orbs = cusps_and_orbits(N)
    reps = [c[0] for c in classes]
    # (1) wrong order formula (d/2) B({x g / N}) fails the degree-zero test
    wrong = lambda x, y, g: Fr(gcd(y, N), 2) * B(frac(Fr(x * g, N)))
    check("NC N=25: wrong order formula (d/2)B({xg/N}) violates degree zero",
          any(sum(wrong(x, y, g) for (x, y) in reps) != 0 for g in range(1, n + 1)))
    # (2) wrong width d instead of N/d is rejected by the brute force
    bad = False
    for (x, y) in reps:
        X, Y = lift(N, x, y)
        hp, _ = width(N, X, Y)
        if hp != gcd(y, N):
            bad = True
    check("NC N=25: width formula d (instead of N/d) is rejected", bad)
    # (3) m = e_1 is not in Lambda_N: its order at [0,1] is 1/12, not an integer
    m = [1] + [0] * (n - 1)
    check("NC N=25: u_{e_1} has non-integral order 1/12 at [0,1]",
          sum(m[g - 1] * paper_order(N, 0, 1, g) for g in range(1, n + 1)) == Fr(1, 12))
    # (4) 12 | sum m but N does not divide sum g^2 m: q-exponent non-integral
    m = [12] + [0] * (n - 1)
    check("NC N=25: m = 12 e_1 has 12 | sum m, N not | sum g^2 m, and non-integral q-exponent",
          sum(m) % 12 == 0 and 12 % N != 0 and q_exponent(N, m).denominator != 1)
    # (5) a wrong normalisation (N/d)/2 * B({xg/d}) disagrees with the Siegel derivation
    bad5 = False
    for (x, y) in reps:
        X, Y = lift(N, x, y)
        hp, _ = width(N, X, Y)
        for g in range(1, n + 1):
            if siegel_order(N, X, Y, g, hp) != Fr(N // gcd(y, N), 2) * B(frac(Fr(x * g, gcd(y, N)))):
                bad5 = True
    check("NC N=25: wrong normalisation (N/d)/2 B({xg/d}) disagrees with the Siegel derivation", bad5)
    # (6) the leading exponent N B(g/N)/2 is wrong for a representative outside (0, N)
    s1, e1, f1 = laurent_E(N, N + 1, 3 * N)
    check("NC N=25: for g = N+1 the actual q-exponent differs from N B(g/N)/2",
          e1 != Fr(N, 2) * B(Fr(N + 1, N)))


def main():
    levels = [5, 7, 11, 13, 25, 49, 121, 125]
    for N in levels:
        run_level(N)
    negative_controls()
    expected = 14 * len(levels) + 6
    if NCHECKS[0] != expected:
        print("FAIL check count %d != %d" % (NCHECKS[0], expected))
        return 1
    if FAILURES:
        print("RESULT: FAIL (%d failures)" % len(FAILURES))
        return 1
    print("RESULT: PASS (%d checks)" % NCHECKS[0])
    return 0


if __name__ == "__main__":
    try:
        rc = main()
    except Exception as e:  # fail closed
        print("RESULT: FAIL (exception %s: %s)" % (type(e).__name__, e))
        rc = 1
    sys.exit(rc)
