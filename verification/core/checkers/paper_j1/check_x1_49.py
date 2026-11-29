#!/usr/bin/env python3
"""Exact checks for the direct proof that X_1(49) has a rational point of order 2
(proof of Proposition prop:ppindex(b), sec_j1pp.tex lines 286-292), and for the lattice computations of
Section 14.5 (eq:ppindex) that the statement "not in C^oo(49)" relies on.

Checked identities:
  * genus of X_0(49) is 1 (brute force on P^1(Z/49), Riemann-Hurwitz over the j-line);
  * eta(z)/eta(49z) satisfies the conditions of (Lig) and has divisor 2((0)-(oo)) on X_0(49);
  * deg(X_1(49) -> X_0(49)) = 21; ramification indices over every cusp of X_0(49) (width ratios);
    unramified over 0 and oo; the fibres over 0 and oo are the 21 cusps with gcd(y,49)=1 (one G_Q-orbit)
    and the 21 rational cusps;
  * eta(z)/eta(49z) = u_m, m = (1,...,1), as q-series (exact, up to q^400), m in Lambda_49, and
    div(u_m) = 2(Z_0 - Z_oo) from eq:pporder;
  * pi_*(Z_0 - Z_oo) = 21((0)-(oo)) and gcd(21, 2) = 1;
  * C^rat(N), C^oo(N), Z^k/pr(P) for N = 25, 49, 121 by exact integer elimination;
    7^3*113*2437*1940454849859 = |C^oo(49)| is odd; (1,0,0,0) is not in pr(P), (2,0,0,0) is.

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


def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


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


def classes_under(N, moves):
    vecs = [(x, y) for x in range(N) for y in range(N) if gcd(gcd(x, y), N) == 1]
    idx = {v: i for i, v in enumerate(vecs)}
    uf = UF(len(vecs))
    for i, v in enumerate(vecs):
        for mv in moves:
            uf.union(i, idx[mv(v)])
    cl = {}
    for i, v in enumerate(vecs):
        cl.setdefault(uf.find(i), []).append(v)
    classes = [sorted(c) for _, c in sorted(cl.items())]
    return classes, {v: ci for ci, c in enumerate(classes) for v in c}


def x1_data(N):
    classes, cls_of = classes_under(N, [lambda v: ((v[0] + v[1]) % N, v[1]),
                                        lambda v: ((-v[0]) % N, (-v[1]) % N)])
    r = primitive_root(N)
    uf = UF(len(classes))
    for ci, c in enumerate(classes):
        uf.union(ci, cls_of[(c[0][0], (r * c[0][1]) % N)])
    orb = {}
    for ci in range(len(classes)):
        orb.setdefault(uf.find(ci), []).append(ci)
    return classes, cls_of, [o for _, o in sorted(orb.items())]


def x0_data(N):
    r = primitive_root(N)
    ri = pow(r, -1, N)
    return classes_under(N, [lambda v: ((v[0] + v[1]) % N, v[1]),
                             lambda v: ((r * v[0]) % N, (ri * v[1]) % N)])


def lift(N, x, y):
    for t in range(0, 50):
        for s in range(0, 50):
            X, Y = x + N * s, y + N * t
            if Y != 0 and gcd(X, Y) == 1:
                return X, Y
    return None


def width(N, X, Y, group):
    for h in range(1, N + 1):
        a11, a21, a22 = 1 - h * X * Y, -h * Y * Y, 1 + h * X * Y
        if group == 0 and a21 % N == 0:
            return h
        if group == 1 and a21 % N == 0 and (a11 - 1) % N == 0 and (a22 - 1) % N == 0:
            return h
    return None


def order_Eg(N, x, y, g):
    d = gcd(y, N)
    return Fr(d, 2) * B(frac(Fr(x * g, d)))


# ---------- exact integer linear algebra ----------
def bareiss_det(Mat):
    A = [row[:] for row in Mat]
    n = len(A)
    if n == 0:
        return 1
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


def diagonalize(Mat, modulus=None):
    """Unimodular row/column operations (and, if modulus D is given, reduction mod D, which is allowed when
    D Z^n lies in the row lattice).  Returns the list of cyclic orders of Z^n / (row lattice)."""
    A = [row[:] for row in Mat]
    m, n = len(A), len(A[0])
    if modulus:
        A = [[v % modulus for v in row] for row in A]
    t = 0
    while t < min(m, n):
        best = None
        for i in range(t, m):
            for j in range(t, n):
                if A[i][j] != 0 and (best is None or abs(A[i][j]) < abs(A[best[0]][best[1]])):
                    best = (i, j)
        if best is None:
            break
        i0, j0 = best
        A[t], A[i0] = A[i0], A[t]
        for row in A:
            row[t], row[j0] = row[j0], row[t]
        while True:
            piv = A[t][t]
            changed = False
            for i in range(t + 1, m):
                if A[i][t] != 0:
                    q = A[i][t] // piv
                    ri, rt = A[i], A[t]
                    for j in range(t, n):
                        ri[j] -= q * rt[j]
                        if modulus:
                            ri[j] %= modulus
                    if ri[t] != 0:
                        changed = True
            for j in range(t + 1, n):
                if A[t][j] != 0:
                    q = A[t][j] // piv
                    for i in range(t, m):
                        A[i][j] -= q * A[i][t]
                        if modulus:
                            A[i][j] %= modulus
                    if A[t][j] != 0:
                        changed = True
            if not changed:
                break
            cand = [(abs(A[i][t]), i, t) for i in range(t, m) if A[i][t] != 0] + \
                   [(abs(A[t][j]), t, j) for j in range(t, n) if A[t][j] != 0]
            _, i1, j1 = min(cand)
            A[t], A[i1] = A[i1], A[t]
            for row in A:
                row[t], row[j1] = row[j1], row[t]
        t += 1
    orders = []
    for i in range(n):
        v = abs(A[i][i]) if i < t else 0
        if modulus:
            v = gcd(v, modulus) if v else modulus
        orders.append(v)
    return orders


def invariant_factors(orders):
    a = list(orders)
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            x, y = a[i], a[j]
            if x == 0 or y == 0:
                a[i], a[j] = (gcd(x, y), 0)
            else:
                g = gcd(x, y)
                a[i], a[j] = g, x * y // g
    return [v for v in a if v != 1]


def echelon_with_transform(Mat):
    A = [row[:] for row in Mat]
    m, k = len(A), len(A[0])
    U = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    r = 0
    pivots = []
    for c in range(k):
        while True:
            nz = [i for i in range(r, m) if A[i][c] != 0]
            if len(nz) <= 1:
                break
            ip = min(nz, key=lambda i: abs(A[i][c]))
            A[r], A[ip] = A[ip], A[r]
            U[r], U[ip] = U[ip], U[r]
            for i in range(r + 1, m):
                if A[i][c] != 0:
                    q = A[i][c] // A[r][c]
                    A[i] = [a - q * b for a, b in zip(A[i], A[r])]
                    U[i] = [a - q * b for a, b in zip(U[i], U[r])]
        nz = [i for i in range(r, m) if A[i][c] != 0]
        if nz:
            ip = nz[0]
            A[r], A[ip] = A[ip], A[r]
            U[r], U[ip] = U[ip], U[r]
            pivots.append((r, c))
            r += 1
    return A, U, r, pivots


def in_row_lattice(H, pivots, v):
    t = list(v)
    for (r, c) in pivots:
        if t[c] % H[r][c] != 0:
            return False
        q = t[c] // H[r][c]
        t = [a - q * b for a, b in zip(t, H[r])]
    return all(a == 0 for a in t)


def matmul(A, Bm):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*Bm)] for row in A]


def lam_basis(N):
    n = (N - 1) // 2
    M = 12 * N
    w = [next(t for t in range(M) if t % 12 == 1 and (t - g * g) % N == 0) for g in range(1, n + 1)]
    basis = []
    for gi in range(1, n):
        v = [0] * n
        v[gi], v[0] = 1, -w[gi]
        basis.append(v)
    v = [0] * n
    v[0] = M
    basis.append(v)
    return basis


def groups(N):
    """Return dict with C^rat, C^oo, Z^k/pr(P), and auxiliary data (orbit order, P_pr echelon)."""
    n = (N - 1) // 2
    classes, cls_of, orbs = x1_data(N)
    reps = [classes[o[0]][0] for o in orbs]
    rational = [i for i, o in enumerate(orbs) if len(o) == 1]
    nonrat = [i for i, o in enumerate(orbs) if len(o) > 1]
    io = next(i for i, o in enumerate(orbs) if cls_of[(1, 0)] in o)
    basis = lam_basis(N)
    rows = []
    for v in basis:
        row = []
        for (x, y) in reps:
            o = sum(v[g - 1] * order_Eg(N, x, y, g) for g in range(1, n + 1))
            if o.denominator != 1:
                return None
            row.append(int(o))
        if sum(row[i] * len(orbs[i]) for i in range(len(orbs))) != 0:
            return None
        rows.append(row)
    cols = [i for i in range(len(orbs)) if i != io]
    A = [[r[i] for i in cols] for r in rows]
    D = abs(bareiss_det(A))
    crat = invariant_factors(diagonalize(A, D)) if D else None
    # projection to non-rational orbits, ordered by (d, x)
    nonrat.sort(key=lambda i: (gcd(reps[i][1], N), min(reps[i][0] % gcd(reps[i][1], N),
                                                      (-reps[i][0]) % gcd(reps[i][1], N))))
    Ppr = [[r[i] for i in nonrat] for r in rows]
    idx_orders = invariant_factors(diagonalize(Ppr))
    H, U, rank, piv = echelon_with_transform(Ppr)
    K = U[rank:]
    ratcols = [i for i in rational if i != io]
    Arat = [[r[i] for i in ratcols] for r in rows]
    R = matmul(K, Arat) if K else []
    kern_ok = all(all(x == 0 for x in row) for row in matmul(K, Ppr)) if K else True
    Dinf = abs(bareiss_det(R)) if R else 1
    cinf = invariant_factors(diagonalize(R, Dinf)) if R and Dinf else []
    return dict(n=n, orbs=orbs, reps=reps, nonrat=nonrat, rational=rational, crat=crat, D=D,
                cinf=cinf, Dinf=Dinf, idx=idx_orders, H=H, piv=piv, rank=rank, Ppr=Ppr, kern_ok=kern_ok)


def prod(xs):
    r = 1
    for x in xs:
        r *= x
    return r


def series_mul_factor(s, k, prec, power=1):
    """Multiply truncated series s (list) by (1 - q^k)^power, power = +1 or -1."""
    if power == 1:
        for i in range(prec, k - 1, -1):
            s[i] -= s[i - k]
    else:
        for i in range(k, prec + 1):
            s[i] += s[i - k]
    return s


def main():
    N = 49
    # 1. genus of X_0(49)
    # P^1(Z/49) = Gamma_0(49) \\ SL_2(Z) (bottom rows): primitive vectors modulo scalars (a primitive root)
    rr = primitive_root(N)
    pts, _ = classes_under(N, [lambda v: ((rr * v[0]) % N, (rr * v[1]) % N)])
    pcls = {v: i for i, c in enumerate(pts) for v in c}
    act = lambda v, M: ((v[0] * M[0] + v[1] * M[2]) % N, (v[0] * M[1] + v[1] * M[3]) % N)
    S, ST, T = (0, -1, 1, 0), (0, -1, 1, 1), (1, 1, 0, 1)
    mu = len(pts)
    nu2 = sum(1 for i, c in enumerate(pts) if pcls[act(c[0], S)] == i)
    nu3 = sum(1 for i, c in enumerate(pts) if pcls[act(c[0], ST)] == i)
    seen, nuinf = set(), 0
    for i, c in enumerate(pts):
        if i in seen:
            continue
        nuinf += 1
        j = i
        while j not in seen:
            seen.add(j)
            j = pcls[act(pts[j][0], T)]
    genus = 1 + Fr(mu, 12) - Fr(nu2, 4) - Fr(nu3, 3) - Fr(nuinf, 2)
    print("   X_0(49): mu=%d nu2=%d nu3=%d nu_inf=%d genus=%s" % (mu, nu2, nu3, nuinf, genus))
    check("X_0(49) has index 56 and genus 1", mu == 56 and genus == 1)

    # 2. (Lig) for eta(z)/eta(49z)
    r = {1: 1, 49: -1}
    lig = (sum(r.values()) == 0 and sum(dl * e for dl, e in r.items()) % 24 == 0 and
           sum((N // dl) * e for dl, e in r.items()) % 24 == 0)
    sq = Fr(1, 49)
    lig = lig and sq == Fr(1, 7) ** 2
    check("eta(z)/eta(49z): sum r=0, sum d r = 0 mod 24, sum (N/d) r = 0 mod 24, prod d^r a rational square", lig)
    divs = [1, 7, 49]
    ordlig = {d: sum(e * Fr(N * gcd(d, dl) ** 2, 24 * gcd(d, N // d) * d * dl) for dl, e in r.items()) for d in divs}
    print("   order of eta(z)/eta(49z) at the cusps of level 1, 7, 49:", [str(ordlig[d]) for d in divs])
    check("div(eta(z)/eta(49z)) = 2(0) - 2(oo) on X_0(49) (level-7 cusps: order 0)",
          ordlig[1] == 2 and ordlig[7] == 0 and ordlig[49] == -2)

    # 3. the covering X_1(49) -> X_0(49)
    classes, cls_of, orbs = x1_data(N)
    cl0, of0 = x0_data(N)
    nprim = sum(1 for x in range(N) for y in range(N) if gcd(gcd(x, y), N) == 1)
    check("[SL2(Z): +-Gamma_1(49)] = %d, [SL2(Z): Gamma_0(49)] = 56, degree 21" % (nprim // 2),
          nprim % 2 == 0 and nprim // 2 == 21 * 56 and len(pts) == 56)
    check("X_1(49) has 60 cusps, X_0(49) has 8", len(classes) == 60 and len(cl0) == 8)
    w1 = {}
    for ci, c in enumerate(classes):
        X, Y = lift(N, *c[0])
        w1[ci] = width(N, X, Y, 1)
    w0 = {}
    for ci, c in enumerate(cl0):
        X, Y = lift(N, *c[0])
        w0[ci] = width(N, X, Y, 0)
    img = {ci: of0[c[0]] for ci, c in enumerate(classes)}
    img_ok = all(len({of0[v] for v in c}) == 1 for c in classes)
    fib = {}
    for ci in range(len(classes)):
        fib.setdefault(img[ci], []).append(ci)
    ram_ok = all(w1[ci] % w0[img[ci]] == 0 for ci in w1)
    sum_e = {c0: sum(w1[ci] // w0[c0] for ci in fib.get(c0, [])) for c0 in range(len(cl0))}
    check("projection to X_0(49) well defined; sum of ramification indices over each cusp of X_0(49) is 21",
          img_ok and ram_ok and all(v == 21 for v in sum_e.values()))
    c0_zero, c0_inf = of0[(0, 1)], of0[(1, 0)]
    Z0 = sorted(fib[c0_zero])
    Zinf = sorted(fib[c0_inf])
    check("unramified over 0 and oo: 21 cusps of width %d over 0, 21 of width 1 over oo" % w0[c0_zero],
          len(Z0) == 21 and len(Zinf) == 21 and all(w1[ci] == w0[c0_zero] == 49 for ci in Z0) and
          all(w1[ci] == w0[c0_inf] == 1 for ci in Zinf))
    orb_of = {ci: k for k, o in enumerate(orbs) for ci in o}
    check("Z_0 is one G_Q-orbit (gcd(y,49)=1); Z_oo is the set of the 21 rational cusps [x,0]",
          len({orb_of[ci] for ci in Z0}) == 1 and len(orbs[orb_of[Z0[0]]]) == 21 and
          all(gcd(classes[ci][0][1], N) == 1 for ci in Z0) and
          sorted(o[0] for o in orbs if len(o) == 1) == Zinf and all(classes[ci][0][1] == 0 for ci in Zinf))
    lev7 = [c0 for c0 in range(len(cl0)) if gcd(cl0[c0][0][1], N) == 7]
    check("over each of the 6 level-7 cusps of X_0(49): 3 cusps of X_1(49), each with e = 7",
          len(lev7) == 6 and all(len(fib[c0]) == 3 and all(w1[ci] // w0[c0] == 7 for ci in fib[c0]) for c0 in lev7))

    # 4. eta(z)/eta(49z) = u_m, m = (1,...,1)
    n = 24
    m1 = [1] * n
    in_lam = sum(m1) % 12 == 0 and sum(g * g for g in range(1, n + 1)) % N == 0
    expo = sum(Fr(N, 2) * B(Fr(g, N)) for g in range(1, n + 1))
    check("m = (1,...,1) lies in Lambda_49 and the q-exponent of u_m is -2 = (1-49)/24",
          in_lam and expo == -2 and Fr(1 - 49, 24) == -2)
    prec = 400
    s1 = [1] + [0] * prec
    for g in range(1, n + 1):
        k = 1
        while True:
            a1, a2 = (k - 1) * N + g, k * N - g
            if a1 > prec and a2 > prec:
                break
            for e in (a1, a2):
                if e <= prec:
                    series_mul_factor(s1, e, prec)
            k += 1
    s2 = [1] + [0] * prec
    for k in range(1, prec + 1):
        series_mul_factor(s2, k, prec)
    for k in range(1, prec // N + 1):
        series_mul_factor(s2, N * k, prec, power=-1)
    check("prod_g E_g = q^-2 prod_{49 not | n}(1-q^n) = eta(z)/eta(49z) up to q^%d (exact)" % prec, s1 == s2)
    ords = {ci: sum(order_Eg(N, classes[ci][0][0], classes[ci][0][1], g) for g in range(1, n + 1))
            for ci in range(len(classes))}
    good = all(ords[ci] == (2 if ci in Z0 else (-2 if ci in Zinf else 0)) for ci in ords)
    check("div(u_m) = 2(Z_0 - Z_oo) on X_1(49) by eq:pporder (= pi^* div(eta(z)/eta(49z)))", good)

    # 5. pushforward and the order-2 argument
    push = {}
    for ci in Z0:
        push[img[ci]] = push.get(img[ci], 0) + 1
    for ci in Zinf:
        push[img[ci]] = push.get(img[ci], 0) - 1
    check("pi_*(Z_0 - Z_oo) = 21((0) - (oo)); gcd(21, 2) = 1",
          push == {c0_zero: 21, c0_inf: -21} and gcd(21, 2) == 1)

    # 6. lattice computations
    G49 = groups(49)
    print("   N=49: C^rat =", G49["crat"], " C^oo =", G49["cinf"], " Z^k/pr(P) =", G49["idx"])
    check("N=49: C^rat(49) = Z/7 x Z/52367710906884085342 and |C^rat| = |det|",
          G49["crat"] == [7, 52367710906884085342] and prod(G49["crat"]) == G49["D"])
    check("N=49: C^oo(49) = Z/7 x Z/26183855453442042671 (kernel of pr computed exactly)",
          G49["kern_ok"] and G49["cinf"] == [7, 26183855453442042671] and prod(G49["cinf"]) == G49["Dinf"])
    check("N=49: Z^4/pr(P) = Z/2 and |C^rat| = |C^oo| * |Z^4/pr(P)|",
          len(G49["nonrat"]) == 4 and G49["idx"] == [2] and G49["D"] == G49["Dinf"] * 2)
    check("N=49: 7^3*113*2437*1940454849859 = 7*26183855453442042671 = |C^oo(49)|, odd",
          7 ** 3 * 113 * 2437 * 1940454849859 == 7 * 26183855453442042671 == G49["Dinf"] and G49["Dinf"] % 2 == 1)
    e1 = [1, 0, 0, 0]
    check("N=49: pr(Z_0 - Z_oo) = (1,0,0,0) is not in pr(P), and (2,0,0,0) is",
          not in_row_lattice(G49["H"], G49["piv"], e1) and in_row_lattice(G49["H"], G49["piv"], [2, 0, 0, 0]))
    ws = []
    for mask in range(1, 16):
        w = [(mask >> j) & 1 for j in range(4)]
        if all(sum(a * b for a, b in zip(w, row)) % 2 == 0 for row in G49["Ppr"]):
            ws.append(w)
    print("   N=49: parity functionals vanishing on pr(P) (coordinates: O_1, O_{7,1}, O_{7,2}, O_{7,3}):", ws)
    check("N=49: exactly one nonzero parity functional vanishes on pr(P), and it is odd on (1,0,0,0)",
          len(ws) == 1 and ws[0][0] == 1)
    # explicit form of the parity functional: for m in Lambda_49 the sum of the orders of u_m at the four
    # non-rational orbits equals 2*sum_{7|g} m_g - 2*(sum m)/12, an even integer
    par_ok = True
    for v in lam_basis(49):
        T = sum(sum(v[g - 1] * order_Eg(49, G49["reps"][i][0], G49["reps"][i][1], g) for g in range(1, 25))
                for i in G49["nonrat"])
        S7 = sum(v[g - 1] for g in range(1, 25) if g % 7 == 0)
        if T != 2 * S7 - 2 * Fr(sum(v), 12) or T % 2 != 0:
            par_ok = False
    check("N=49: on Lambda_49, sum of orders at the non-rational orbits = 2 sum_{7|g} m_g - 2 (sum m)/12 (even)",
          par_ok)
    # pushforward argument: every rational cusp lies over oo, so pi_* kills C^oo(49)
    check("N=49: every rational cusp of X_1(49) maps to oo of X_0(49) (pi_* kills C^oo(49))",
          all(img[o[0]] == c0_inf for o in orbs if len(o) == 1))
    # context: Proposition 14.9(a),(c)
    G25 = groups(25)
    print("   N=25: C^rat =", G25["crat"], " C^oo =", G25["cinf"], " Z^k/pr(P) =", G25["idx"])
    check("N=25: C^rat(25) = C^oo(25) = Z/227555, pr(P) = Z^3",
          G25["crat"] == [227555] and G25["cinf"] == [227555] and G25["idx"] == [] and len(G25["nonrat"]) == 3)
    G121 = groups(121)
    print("   N=121: |C^rat| =", G121["D"], " Z^k/pr(P) =", G121["idx"])
    print("   N=121: C^rat =", G121["crat"])
    print("   N=121: C^oo  =", G121["cinf"])
    check("N=121: C^rat(121)/C^oo(121) = Z/25 (cyclic), |C^rat| = 25 |C^oo|",
          G121["idx"] == [25] and len(G121["nonrat"]) == 6 and G121["D"] == 25 * G121["Dinf"] and
          prod(G121["crat"]) == G121["D"] and prod(G121["cinf"]) == G121["Dinf"] and G121["kern_ok"])

    # 7. negative controls
    print("-- negative controls (each must be detected) --")
    rbad = {1: 1, 7: -1}
    check("NC: eta(z)/eta(7z) fails the (Lig) condition sum d r = 0 mod 24",
          sum(dl * e for dl, e in rbad.items()) % 24 != 0)
    check("NC: a claimed even order 2*|C^oo(49)| is rejected", 2 * 26183855453442042671 * 7 != G49["Dinf"])
    check("NC: invariant factors of diag(2,3,4,0) are [2, 12, 0]; of [[2,4],[6,8]] are [2, 4]",
          invariant_factors(diagonalize([[2, 0, 0, 0], [0, 3, 0, 0], [0, 0, 4, 0], [0, 0, 0, 0]])) == [2, 12, 0]
          and invariant_factors(diagonalize([[2, 4], [6, 8]])) == [2, 4])
    check("NC: lattice membership: (1,1) not in span{(2,0),(0,2)}, (2,2) is",
          not in_row_lattice([[2, 0], [0, 2]], [(0, 0), (1, 1)], [1, 1]) and
          in_row_lattice([[2, 0], [0, 2]], [(0, 0), (1, 1)], [2, 2]))
    check("NC: N=25: (1,0,0) lies in pr(P) (no 2-torsion obstruction there)",
          in_row_lattice(G25["H"], G25["piv"], [1, 0, 0]))
    m_bad = [1] + [0] * 23
    check("NC: m = e_1 gives a non-integral divisor (order 1/12 on Z_0)",
          sum(order_Eg(N, 0, 1, g) * m_bad[g - 1] for g in range(1, 25)) == Fr(1, 12))
    check("NC: a series identity with one factor removed fails",
          s1 != series_mul_factor(list(s2), 1, prec, power=-1))

    expected = 30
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
