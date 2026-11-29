#!/usr/bin/env python3
"""check_ppower.py -- exact checks for proofs/J1_PRIME_POWER_PROOF.md (levels N = p^a), source checker suite.

Standard library only, exact integer arithmetic, deterministic, no assert, fails closed (exit code 1).

 (P1) Cusps of Gamma_1(N), N = 25, 49, 125: class [x, y] = +-(x mod gcd(y,N), y mod N).
      <d>_*[x,y] = [x/d, dy];  T_r[x,y] = [x/r, y] + r [x, ry]  (r = 2, 3, 7, 11), on random reduced fractions.
      Negative control: the formula (r+1)[x,y] fails.
 (P2) Lemma 3.1 for N = 25, 49 inside SL_2(Z/N): |Lam/K| = p^(a+2), |Gamma'/K| = p^a, <Gamma', T> = Lam,
      stability under alpha_d.  Negative control: <Gamma', T^p> is not Lam.
 (P3) Lemma 2.1 for N = 25, 49, 125 and l = 2, 3, 7, 11: the vector m of the proof satisfies (2.1) and reduces to c.
      Negative control: for l = 2 and a lift with odd sum, dropping the term y e_{g_0} violates 12 | sum m.
 (P4) C^rat(25) computed from the lattice (2.1) is cyclic of order 227555 (published value); C^rat(49) is printed.
"""
import sys
import random
from fractions import Fraction
from math import gcd

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)


def xgcd(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        qt = a // b
        a, b = b, a - qt * b
        x0, x1 = x1, x0 - qt * x1
        y0, y1 = y1, y0 - qt * y1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return a, x0, y0


def sl2_bottom(c, d):
    g, x, y = xgcd(c, d)
    if g != 1:
        return None
    return (y, -x, c, d)


def sigma(d, N):
    k = 0
    while True:
        low = d % N + N * k
        if gcd(N, low) == 1:
            M = sl2_bottom(N, low)
            if M is not None:
                return M
        k += 1


def class_pair(X, Y, N):
    d = gcd(Y % N, N)
    c1 = (Y % N, X % d)
    c2 = ((-Y) % N, (-X) % d)
    return min(c1, c2)


def class_frac(x, y, N):
    g = gcd(x, y)
    if g == 0:
        return None
    x, y = x // g, y // g
    return class_pair(x, y, N)


def p1():
    rng = random.Random(1)
    neg = False
    for N in (25, 49, 125):
        p = 5 if N % 5 == 0 else 7
        for r in (2, 3, 7, 11):
            if N % r == 0:
                continue
            sr = sigma(r, N)
            rinv = pow(r, -1, N)
            for trial in range(300):
                while True:
                    x = rng.randint(-200, 200)
                    y = rng.randint(0, 400)
                    if gcd(x, y) == 1:
                        break
                got = {}
                for j in range(r):
                    cl = class_frac(x + j * y, r * y, N)
                    got[cl] = got.get(cl, 0) + 1
                X, Y = r * x, y
                cl = class_frac(sr[0] * X + sr[1] * Y, sr[2] * X + sr[3] * Y, N)
                got[cl] = got.get(cl, 0) + 1
                exp = {}
                c1 = class_pair(rinv * x, y, N)
                c2 = class_pair(x, r * y, N)
                exp[c1] = exp.get(c1, 0) + 1
                exp[c2] = exp.get(c2, 0) + r
                check(got == exp, "P1: T_%d on [%d,%d] at N=%d" % (r, x, y, N))
                if got != {class_pair(x, y, N): r + 1}:
                    neg = True
        for d in range(1, N):
            if d % p == 0:
                continue
            sd = sigma(d, N)
            dinv = pow(d, -1, N)
            for trial in range(20):
                while True:
                    x = rng.randint(-200, 200)
                    y = rng.randint(0, 400)
                    if gcd(x, y) == 1:
                        break
                cl = class_frac(sd[0] * x + sd[1] * y, sd[2] * x + sd[3] * y, N)
                check(cl == class_pair(dinv * x, d * y, N), "P1: diamond <%d> at N=%d" % (d, N))
        # number of cusps = number of classes: sum_{d | N} phi(d) phi(N/d) / 2
        classes = set()
        for X in range(N):
            for Y in range(N):
                if gcd(gcd(X, Y), N) == 1:
                    classes.add(class_pair(X, Y, N))

        def phi(n):
            return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)
        ncusp = sum(phi(d) * phi(N // d) for d in range(1, N + 1) if N % d == 0) // 2
        check(len(classes) == ncusp, "P1: number of cusp classes at N=%d: %d vs %d" % (N, len(classes), ncusp))
    check(neg, "P1 negative control")
    print("P1 ok")


def mul(A, B, N):
    return ((A[0] * B[0] + A[1] * B[2]) % N, (A[0] * B[1] + A[1] * B[3]) % N,
            (A[2] * B[0] + A[3] * B[2]) % N, (A[2] * B[1] + A[3] * B[3]) % N)


def closure(gens, N):
    ident = (1, 0, 0, 1)
    seen = {ident}
    stack = [ident]
    while stack:
        g = stack.pop()
        for x in gens:
            h = mul(g, x, N)
            if h not in seen:
                seen.add(h)
                stack.append(h)
    return seen


def p2():
    for (p, a) in ((5, 2), (7, 2)):
        N = p ** a
        q = p ** (a - 1)
        lam = set()
        for al in range(p):
            A = (1 + q * al) % N
            Ainv = pow(A, -1, N)
            for ga in range(p):
                C = (q * ga) % N
                for B in range(N):
                    D = ((1 + B * C) * Ainv) % N
                    lam.add((A, B, C, D))
        check(all((M[0] * M[3] - M[1] * M[2]) % N == 1 and (M[3] - 1) % q == 0 for M in lam), "P2: Lam elements")
        gam = set()
        for ga in range(p):
            C = (q * ga) % N
            for be in range(q):
                B = (p * be) % N
                gam.add((1, B, C, (1 + B * C) % N))
        check(all(M[3] == 1 for M in gam), "P2: Gamma' elements have d = 1 mod N")
        check(len(lam) == p ** (a + 2), "P2: |Lam/K| = p^(a+2) at N=%d" % N)
        check(len(gam) == p ** a and gam <= lam, "P2: |Gamma'/K| = p^a, Gamma' in Lam, N=%d" % N)
        T = (1, 1, 0, 1)
        gens = sorted(gam) + [T]
        check(closure(gens, N) == lam, "P2: <Gamma', T> = Lam at N=%d" % N)
        Tp = (1, p % N, 0, 1)
        check(closure(sorted(gam) + [Tp], N) != lam, "P2 negative control at N=%d" % N)
        for d in range(1, N):
            if d % p == 0:
                continue
            dinv = pow(d, -1, N)
            conj = lambda M: (M[0], (M[1] * d) % N, (M[2] * dinv) % N, M[3])
            check({conj(M) for M in lam} == lam and {conj(M) for M in gam} == gam, "P2: alpha_d stability")
        print("N=%d: |Lam/K|=%d |Gamma'/K|=%d index %d" % (N, len(lam), len(gam), len(lam) // len(gam)))
    print("P2 ok")


def p3():
    rng = random.Random(3)
    neg = False
    for (p, a) in ((5, 2), (7, 2), (5, 3)):
        N = p ** a
        half = (N - 1) // 2
        units = [g for g in range(1, half + 1) if g % p]
        g0 = p ** (a - 1)
        for l in (2, 3, 7, 11):
            if l == p:
                continue  # the theorem excludes l = p
            for trial in range(40):
                c = {g: rng.randint(0, l - 1) for g in units}
                m0 = {g: c[g] + l * rng.randint(-2, 2) for g in units}
                S0 = sum(m0.values())
                S2 = sum(g * g * m0[g] for g in units)
                y = (-S0) % 12
                x = ((S2 + y * g0 * g0) * pow(3 * l, -1, N)) % N
                m = dict(m0)
                m[1] += l * x
                m[2] -= l * x
                m[g0] = m.get(g0, 0) + y
                check(sum(m.values()) % 12 == 0, "P3: sum mod 12 (N=%d, l=%d)" % (N, l))
                check(sum(g * g * v for g, v in m.items()) % N == 0, "P3: quadratic condition (N=%d, l=%d)" % (N, l))
                check(all((m[g] - c[g]) % l == 0 for g in units), "P3: residues (N=%d, l=%d)" % (N, l))
                check(g0 % p == 0 and g0 % N != 0 and g0 <= half, "P3: g0")
                if l == 2 and S0 % 2 == 1:
                    m_bad = dict(m0)
                    m_bad[1] += l * x
                    m_bad[2] -= l * x
                    if sum(m_bad.values()) % 12 != 0:
                        neg = True
    check(neg, "P3 negative control")
    print("P3 ok")


def bareiss_det(M):
    A = [row[:] for row in M]
    n = len(A)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def smith(M):
    """invariant factors of Z^n / rows(M), M square nonsingular; arithmetic modulo d = |det M|."""
    n = len(M)
    d = abs(bareiss_det(M))
    if d == 0:
        return None
    A = [[x % d for x in row] for row in M]
    inv = []
    for t in range(n):
        guard = 0
        while True:
            guard += 1
            if guard > 100000:
                return None
            for i in range(t + 1, n):
                b = A[i][t]
                if b == 0:
                    continue
                a = A[t][t]
                if a != 0 and b % a == 0:
                    qt = b // a
                    A[i] = [(v - qt * u) % d for u, v in zip(A[t], A[i])]
                else:
                    g, x, y = xgcd(a, b)
                    ag, bg = a // g, b // g
                    rt, ri = A[t], A[i]
                    A[t] = [(x * u + y * v) % d for u, v in zip(rt, ri)]
                    A[i] = [(ag * v - bg * u) % d for u, v in zip(rt, ri)]
            dirty = False
            for j in range(t + 1, n):
                b = A[t][j]
                if b == 0:
                    continue
                a = A[t][t]
                if a != 0 and b % a == 0:
                    qt = b // a
                    for row in A:
                        row[j] = (row[j] - qt * row[t]) % d
                else:
                    g, x, y = xgcd(a, b)
                    ag, bg = a // g, b // g
                    for row in A:
                        u, v = row[t], row[j]
                        row[t] = (x * u + y * v) % d
                        row[j] = (ag * v - bg * u) % d
                    dirty = True
            if dirty:
                continue
            pv = gcd(A[t][t], d)
            bad = None
            for i in range(t + 1, n):
                for j in range(t + 1, n):
                    if A[i][j] % pv != 0:
                        bad = i
                        break
                if bad is not None:
                    break
            if bad is None:
                inv.append(pv)
                break
            A[t] = [(u + v) % d for u, v in zip(A[t], A[bad])]
    prod = 1
    for x in inv:
        prod *= x
    if prod != d:
        return None
    xs = [x for x in inv if x != 1]
    changed = True
    while changed:
        changed = False
        xs.sort()
        for i in range(len(xs)):
            for j in range(i + 1, len(xs)):
                if xs[j] % xs[i] != 0:
                    g = gcd(xs[i], xs[j])
                    xs[i], xs[j] = g, xs[i] // g * xs[j]
                    changed = True
        xs = [x for x in xs if x != 1]
    return sorted(xs)


def kernel(basis, f, M):
    """basis of {v in span(basis) : f(v) = 0 mod M} (f additive, values taken mod M)."""
    basis = [v[:] for v in basis]
    vals = [f(v) % M for v in basis]
    piv = None
    for i in range(len(basis)):
        if vals[i] == 0:
            continue
        if piv is None:
            piv = i
            continue
        a, b = vals[piv], vals[i]
        while b:
            qt = a // b
            basis[piv] = [x - qt * y for x, y in zip(basis[piv], basis[i])]
            a, b = b, a - qt * b
            basis[piv], basis[i] = basis[i], basis[piv]
        vals[piv], vals[i] = a, 0
    if piv is not None:
        mult = M // gcd(vals[piv], M)
        basis[piv] = [mult * x for x in basis[piv]]
    return basis


def B2(x):
    x = x - (x.numerator // x.denominator)
    return x * x - x + Fraction(1, 6)


def crat(p, a):
    N = p ** a
    n = (N - 1) // 2
    gs = list(range(1, n + 1))
    basis = [[1 if i == k else 0 for i in range(n)] for k in range(n)]
    basis = kernel(basis, lambda v: sum(v), 12)
    basis = kernel(basis, lambda v: sum(gs[k] ** 2 * v[k] for k in range(n)), N)
    orbits = [(1, 0, (N - N // p) // 2)]
    for i in range(1, a + 1):
        d = p ** i
        size = 1 if i == a else p ** (a - i) - p ** (a - i - 1)
        for x in range(1, d // 2 + 1):
            if x % p:
                orbits.append((d, x, size))
    rows = []
    for m in basis:
        check(sum(m) % 12 == 0 and sum(gs[k] ** 2 * m[k] for k in range(n)) % N == 0, "P4: lattice")
        div = []
        deg = 0
        for (d, x, sz) in orbits:
            o = sum(m[k] * d * B2(Fraction(x * gs[k], d)) / 2 for k in range(n))
            check(o.denominator == 1, "P4: integral order N=%d" % N)
            div.append(int(o))
            deg += int(o) * sz
        check(deg == 0, "P4: degree N=%d" % N)
        rows.append(div[:-1])
    check(orbits[-1][2] == 1 and len(rows) == len(rows[0]), "P4: shape N=%d" % N)
    return smith(rows)


def p4():
    inv25 = crat(5, 2)
    check(inv25 == [227555], "P4: C^rat(25) = %s, expected [227555]" % inv25)
    check(inv25 != [227556], "P4 negative control")
    print("C^rat(25) =", inv25)
    print("C^rat(49) =", crat(7, 2))
    print("P4 ok")


def main():
    p1()
    p2()
    p3()
    p4()
    if FAIL:
        print("RESULT: FAIL (%d)" % len(FAIL))
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
