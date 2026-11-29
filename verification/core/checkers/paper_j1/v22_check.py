#!/usr/bin/env python3
"""Independent exact check of Appendix A ("The computation behind Proposition 14.9").

Everything is recomputed from the definitions: cusps of Gamma_1(N) by union-find on pairs (x,y) mod N,
G_Q-orbits by g_t:[x,y]->[x,y/t], orders of E_g by (14.5) at every cusp, the basis of Lambda_N of the
appendix, the matrices D_N, M_N, H_N, R_N (own row reduction), determinants (Bareiss), invariant factors
(own diagonalisation over Z/D, D = |det|, then gcd/lcm normalisation), the class number formula of
[Yang2, Theorem A] (product over even characters as a circulant determinant), the lattices of check (4),
the unit eta(z)/eta(Nz) of check (5), and the arithmetic of the quoted numbers.
Standard library only, no assert, deterministic; exit 0 iff all checks hold and all negative controls fail.
"""
import sys
from fractions import Fraction as Fr
from math import gcd

POS, NEG = [], []


def check(name, cond):
    POS.append((name, bool(cond)))


def control(name, cond):
    NEG.append((name, bool(cond)))


def B(x):
    return x * x - x + Fr(1, 6)


def frac(x):
    x = Fr(x)
    return x - (x.numerator // x.denominator)


def phi(n):
    r, m, q = n, n, 2
    while q * q <= m:
        if m % q == 0:
            while m % q == 0:
                m //= q
            r -= r // q
        q += 1
    if m > 1:
        r -= r // m
    return r


# ------------------------------------------------------------------ cusps and orbits (brute force)

def cusp_classes(N):
    nodes = [(x, y) for x in range(N) for y in range(N) if gcd(gcd(x, y), N) == 1]
    idx = {v: i for i, v in enumerate(nodes)}
    par = list(range(len(nodes)))

    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a

    def union(a, b):
        a, b = find(a), find(b)
        if a != b:
            par[max(a, b)] = min(a, b)
    for (x, y) in nodes:
        i = idx[(x, y)]
        union(i, idx[((x + y) % N, y)])
        union(i, idx[((-x) % N, (-y) % N)])
    members = {}
    for v in nodes:
        members.setdefault(find(idx[v]), []).append(v)
    classes = {}
    for r, mem in members.items():
        classes[min(mem)] = sorted(mem)
    rep = {}
    for c, mem in classes.items():
        for v in mem:
            rep[v] = c
    return classes, rep


def orbits_of(N, classes, rep):
    units = [t for t in range(1, N) if gcd(t, N) == 1]
    seen, orbs = set(), []
    for c in sorted(classes):
        if c in seen:
            continue
        o = sorted(set(rep[(c[0], (pow(t, -1, N) * c[1]) % N)] for t in units))
        seen.update(o)
        orbs.append(o)
    return orbs


def ordered_orbits(N, p):
    """orbits in the order of the appendix: Z_0, Z_1..Z_{k-1}, rational [x,0] by increasing x.
    For prime N the list is Z_0 followed by the rational cusps."""
    classes, rep = cusp_classes(N)
    orbs = orbits_of(N, classes, rep)
    z0 = [o for o in orbs if gcd(o[0][1], N) == 1]
    zx = {}
    rat = {}
    for o in orbs:
        d = gcd(o[0][1], N)
        if d == p and p != N:
            labels = set(min(c[0] % p, (-c[0]) % p) for c in o)
            if len(labels) != 1:
                return None
            zx[labels.pop()] = o
        elif d == N:
            if len(o) != 1:
                return None
            rat[o[0][0]] = o
    out = [("Z0", 0, z0[0])] if len(z0) == 1 else None
    if out is None:
        return None
    for x in sorted(zx):
        out.append(("Zx", x, zx[x]))
    for x in sorted(rat):
        out.append(("rat", x, rat[x]))
    return out, classes


# ------------------------------------------------------------------ exact linear algebra

def bareiss_det(A):
    M = [row[:] for row in A]
    n = len(M)
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            piv = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if piv is None:
                return 0
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def rank_q(A):
    M = [[Fr(x) for x in row] for row in A]
    r = 0
    ncol = len(M[0]) if M else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def xgcd(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q, a, b = a // b, b, a % b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def unit_to(a, g, D):
    """a unit u mod D with u*a = g mod D, where g = gcd(a, D)"""
    a1, D1 = a // g, D // g
    u0 = pow(a1 % D1, -1, D1) if D1 > 1 else 0
    u = u0 if D1 > 1 else 1
    while gcd(u, D) != 1:
        u += D1
    return u % D


def diag_mod(A, D):
    """cyclic orders of Z^n / (rowspan(A) + D Z^n), A an m x n integer matrix"""
    A = [[x % D for x in row] for row in A]
    m, n = len(A), len(A[0])
    res = []
    t = 0
    while t < n:
        if t >= m:
            res.extend([D] * (n - t))
            break
        best = None
        for i in range(t, m):
            for j in range(t, n):
                if A[i][j]:
                    g = gcd(A[i][j], D)
                    if best is None or g < best[0]:
                        best = (g, i, j)
                        if g == 1:
                            break
            if best is not None and best[0] == 1:
                break
        if best is None:
            res.extend([D] * (n - t))
            break
        g, i, j = best
        A[t], A[i] = A[i], A[t]
        for r in A:
            r[t], r[j] = r[j], r[t]
        u = unit_to(A[t][t], g, D)
        A[t] = [(u * x) % D for x in A[t]]
        clean = True
        for i in range(t + 1, m):
            y = A[i][t]
            if y == 0:
                continue
            if y % g == 0:
                q = y // g
                A[i] = [(a - q * b) % D for a, b in zip(A[i], A[t])]
            else:
                h, s, r = xgcd(g, y)
                rt = [(s * a + r * b) % D for a, b in zip(A[t], A[i])]
                ri = [((y // h) * a - (g // h) * b) % D for a, b in zip(A[t], A[i])]
                A[t], A[i] = rt, ri
                clean = False
                break
        if not clean:
            continue
        for j in range(t + 1, n):
            y = A[t][j]
            if y == 0:
                continue
            if y % g == 0:
                q = y // g
                for r in A:
                    r[j] = (r[j] - q * r[t]) % D
            else:
                h, s, r_ = xgcd(g, y)
                for r in A:
                    a, b = r[t], r[j]
                    r[t], r[j] = (s * a + r_ * b) % D, ((y // h) * a - (g // h) * b) % D
                clean = False
                break
        if not clean:
            continue
        res.append(g)
        t += 1
    return res


def invariant_factors(orders):
    a = [x for x in orders if x != 1]
    changed = True
    while changed:
        changed = False
        for i in range(len(a)):
            for j in range(i + 1, len(a)):
                g = gcd(a[i], a[j])
                l = a[i] // g * a[j]
                if (g, l) != (a[i], a[j]):
                    a[i], a[j] = g, l
                    changed = True
    return sorted(x for x in a if x != 1)


def snf_invariants(A):
    """invariant factors of Z^n / rowspan(A) for a square nonsingular integer matrix A"""
    D = abs(bareiss_det(A))
    if D == 0:
        return None, 0
    if D == 1:
        return [], 1
    orders = diag_mod(A, D)
    prod = 1
    for o in orders:
        prod *= o
    if prod != D:
        return None, D
    return invariant_factors(orders), D


def row_echelon_first_k(Dm, k):
    """unimodular row operations bringing the first k columns of Dm into upper triangular form"""
    M = [row[:] for row in Dm]
    n = len(M)
    for c in range(k):
        while True:
            nz = [i for i in range(c, n) if M[i][c] != 0]
            if not nz:
                return None
            piv = min(nz, key=lambda i: abs(M[i][c]))
            M[c], M[piv] = M[piv], M[c]
            done = True
            for i in range(c + 1, n):
                if M[i][c]:
                    q = M[i][c] // M[c][c]
                    M[i] = [a - q * b for a, b in zip(M[i], M[c])]
                    if M[i][c]:
                        done = False
            if done:
                break
    return M


# ------------------------------------------------------------------ the computation of the appendix

def basis_appendix(N, n):
    rows = []
    r = [0] * n
    r[0] = 12 * N
    rows.append(r)
    for g in range(2, n + 1):
        cg = next(c for c in range(12 * N) if c % 12 == 1 and (c - g * g) % N == 0)
        r = [0] * n
        r[g - 1] = 1
        r[0] -= cg
        rows.append(r)
    return rows


def in_Lambda(m, N):
    return sum(m) % 12 == 0 and sum((g + 1) ** 2 * mg for g, mg in enumerate(m)) % N == 0


def ord_cusp(m, x, y, N):
    d = gcd(y, N)
    return sum((mg * Fr(d, 2) * B(frac(Fr(x * (g + 1), d))) for g, mg in enumerate(m)), Fr(0))


def ord_closed(m, kind, x, N, p):
    G = range(1, len(m) + 1)
    if kind == "Z0":
        return Fr(sum(m), 12)
    if kind == "Zx":
        return sum((mg * Fr(p, 2) * B(frac(Fr(x * g, p))) for g, mg in zip(G, m)), Fr(0))
    return sum((mg * Fr(N, 2) * B(frac(Fr(x * g, N))) for g, mg in zip(G, m)), Fr(0))


_TABLES = {}


def order_table(N, p):
    """T[o][g-1] = order of E_g at the orbit o by (14.5), checked to be the same at every pair (x,y) of
    every cusp of the orbit; also compared with the closed forms of (A.1) for m = e_g."""
    if N in _TABLES:
        return _TABLES[N]
    oo = ordered_orbits(N, p)
    if oo is None:
        return None
    orbs, classes = oo
    n = (N - 1) // 2
    T = []
    consistent, closed_ok = True, True
    for (kind, x, orb) in orbs:
        row = []
        for g in range(1, n + 1):
            vals = set()
            for c in orb:
                for (xx, yy) in classes[c]:
                    d = gcd(yy, N)
                    r = (xx * g) % d if d > 1 else 0
                    vals.add(Fr(6 * r * r - 6 * r * d + d * d, 12 * d))   # (d/2) B(r/d)
            if len(vals) != 1:
                consistent = False
            v = vals.pop()
            eg = [0] * n
            eg[g - 1] = 1
            if v != ord_closed(eg, kind, x, N, p) or v != ord_cusp(eg, orb[0][0], orb[0][1], N):
                closed_ok = False
            row.append(v)
        T.append(row)
    _TABLES[N] = (orbs, T, consistent, closed_ok)
    return _TABLES[N]


def build(N, p, basis):
    tab = order_table(N, p)
    if tab is None:
        return None
    orbs, T, consistent, closed_ok = tab
    D = []
    integral = True
    for m in basis:
        nz = [(g, mg) for g, mg in enumerate(m) if mg]
        row = []
        for o in range(len(orbs)):
            v = sum((mg * T[o][g] for g, mg in nz), Fr(0))
            if v.denominator != 1:
                integral = False
            row.append(v.numerator // v.denominator)
        D.append(row)
    sizes = [len(orb) for (_, _, orb) in orbs]
    return D, orbs, sizes, consistent and integral, closed_ok


class LCG:
    def __init__(self, s):
        self.s = s

    def __call__(self, lo, hi):
        self.s = (6364136223846793005 * self.s + 1442695040888963407) % (1 << 64)
        return lo + (self.s >> 33) % (hi - lo + 1)


def unimodular_mix(rows, rng, steps):
    R = [r[:] for r in rows]
    n = len(R)
    for _ in range(steps):
        i, j = rng(0, n - 1), rng(0, n - 1)
        if i == j:
            continue
        c = rng(-3, 3)
        R[i] = [a + c * b for a, b in zip(R[i], R[j])]
        if rng(0, 4) == 0:
            R[i], R[j] = R[j], R[i]
    return R


def groups(D, k):
    n = len(D)
    M = [row[:-1] for row in D]
    invM, detM = snf_invariants(M)
    E = row_echelon_first_k(D, k)
    if E is None:
        return None
    H = [row[:k] for row in E[:k]]
    Rp = [row[k:] for row in E[k:]]
    R = [row[:-1] for row in Rp]
    zero_block = all(E[i][j] == 0 for i in range(k, n) for j in range(k))
    invH, detH = snf_invariants(H) if k > 0 else ([], 1)
    invR, detR = snf_invariants(R) if n - k > 0 else ([], 1)
    return dict(M=M, H=H, R=R, invM=invM, detM=detM, invH=invH, detH=detH, invR=invR, detR=detR,
                zero_block=zero_block, firstk=[row[:k] for row in D])


def yang_theorem_A(N, p, a):
    """p^{L(p)} prod_{chi even, non-principal} B_{2,chi}/4, L(p) = p^{a-1} - 2a + 2 (N = p^a, p odd)"""
    ph = phi(N)
    L = ph // 2
    g = next(r for r in range(2, N) if gcd(r, N) == 1 and
             all(pow(r, ph // q, N) != 1 for q in range(2, ph + 1) if ph % q == 0 and
                 all(q % s for s in range(2, int(q ** 0.5) + 1))))
    # 2 c_j = 2 N B(a_j/N) = (6 a^2 - 6 a N + N^2) / (3N), a_j = g^j mod N
    A = []
    for j in range(L):
        aj = pow(g, j, N)
        A.append(6 * aj * aj - 6 * aj * N + N * N)
    circ = [[A[(s - r) % L] for s in range(L)] for r in range(L)]
    det_all = Fr(bareiss_det(circ), (3 * N) ** L)   # prod over all even chi of B_{2,chi}
    b_princ = Fr(sum(A), 3 * N)                       # B_{2,chi_0}
    # independent value of B_{2,chi_0} from its definition
    b0 = sum((Fr(N) * B(Fr(x, N)) for x in range(1, N) if gcd(x, N) == 1), Fr(0))
    prod_np = det_all / b_princ
    Lp = p ** (a - 1) - 2 * a + 2
    return Fr(p) ** Lp * prod_np / Fr(4) ** (L - 1), b0 == b_princ, g


def is_prime_td(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    q = 3
    while q * q <= n:
        if n % q == 0:
            return False
        q += 2
    return True


def vp(n, q):
    e = 0
    while n % q == 0:
        n //= q
        e += 1
    return e


NU_TEX = "16124250474926726768381671787269819982773" + "2769529077149551713640748318220623184795"


def main():
    nu = int(NU_TEX)
    check("N1 nu as printed has 81 digits", len(NU_TEX) == 81 and str(nu) == NU_TEX)
    expected = {
        25: dict(n=12, k=3, M=[227555], H=[], R=[227555]),
        49: dict(n=24, k=4, M=[7, 52367710906884085342], H=[2], R=[7, 26183855453442042671]),
        121: dict(n=60, k=6, M=[11, 121, 605, 5 * nu], H=[25], R=[11, 121, 121, nu]),
    }
    results = {}
    rng = LCG(1118)
    for N, p in ((25, 5), (49, 7), (121, 11)):
        n, k = (N - 1) // 2, (p + 1) // 2
        e = expected[N]
        check("S1 N=%d: n=(N-1)/2=%d, k=(p+1)/2=%d, n-k=%d" % (N, n, k, n - k),
              (n, k) == (e["n"], e["k"]))
        # generators
        check("L1 N=%d: e_1 -> (1,1) has order 12N in Z/12 x Z/N, so [Z^n:Lambda_N] = 12N" % N,
              all(not (t % 12 == 0 and t % N == 0) for t in range(1, 12 * N)) and gcd(12, N) == 1)
        bas = basis_appendix(N, n)
        check("L2 N=%d: every b_i lies in Lambda_N; c_g in [0,12N), c_g=1 mod 12, c_g=g^2 mod N" % N,
              all(in_Lambda(b, N) for b in bas))
        check("L3 N=%d: det(b_1,...,b_n) = 12N, so the b_i form a basis of Lambda_N" % N,
              abs(bareiss_det(bas)) == 12 * N)
        # orbits
        built = build(N, p, bas)
        if built is None:
            check("O0 N=%d: orbit structure as in the appendix" % N, False)
            continue
        D, orbs, sizes, consistent, closed_ok = built
        kinds = [kd for (kd, _, _) in orbs]
        z_sizes = sizes[:k]
        check("O1 N=%d: n+1 orbits: Z_0 of p(p-1)/2 cusps, Z_1..Z_{k-1} of p-1 cusps, p(p-1)/2 rational [x,0]" % N,
              len(orbs) == n + 1 and kinds[0] == "Z0" and kinds[1:k] == ["Zx"] * (k - 1)
              and kinds[k:] == ["rat"] * (n + 1 - k) and z_sizes[0] == p * (p - 1) // 2
              and z_sizes[1:] == [p - 1] * (k - 1) and n + 1 - k == p * (p - 1) // 2
              and [x for (_, x, _) in orbs[k:]] == [x for x in range(1, n + 1) if x % p != 0]
              and [x for (_, x, _) in orbs[1:k]] == list(range(1, k)))
        check("O2 N=%d: Z_x = cusps [x',y], gcd(y,N)=p, x'=+-x mod p; Z_0 = cusps with p not dividing y" % N,
              all(all(gcd(c[1], N) == p and ((c[0] - x) % p == 0 or (c[0] + x) % p == 0) for c in orb)
                  for (kd, x, orb) in orbs if kd == "Zx")
              and all(c[1] % p != 0 for c in orbs[0][2]))
        check("A1 N=%d: (14.5) is constant on each orbit (all cusps and all class representatives), "
              "integral, and equal to the closed forms of (A.1)" % N, consistent and closed_ok)
        row1_ok = (D[0][0] == N and all(D[0][x] == p * (6 * x * x - 6 * p * x + p * p) for x in range(1, k))
                   and all(D[0][k + i] == 6 * x * x - 6 * N * x + N * N for i, (_, x, _) in enumerate(orbs[k:])))
        check("A2 N=%d: row of b_1: N at Z_0, p(6x^2-6px+p^2) at Z_x, 6x^2-6Nx+N^2 at [x,0]" % N, row1_ok)
        check("A3 N=%d: D_N is n x (n+1) and every row has degree 0" % N,
              len(D) == n and all(len(r) == n + 1 for r in D)
              and all(sum(a * s for a, s in zip(r, sizes)) == 0 for r in D))
        check("C1 N=%d: rank D_N = n and the first k columns have rank k  (check (1))" % N,
              rank_q(D) == n and rank_q([r[:k] for r in D]) == k)
        G = groups(D, k)
        if G is None:
            check("G0 N=%d: row reduction" % N, False)
            continue
        results[N] = G
        check("G1 N=%d: unimodular row operations give (H *; 0 R') with H nonsingular of size k" % N,
              G["zero_block"] and G["detH"] != 0 and len(G["H"]) == k and len(G["R"]) == n - k
              and all(len(r) == n - k for r in G["R"]))
        check("G2 N=%d: |det M| = |det H| |det R|" % N, G["detM"] == G["detH"] * G["detR"])
        check("T1 N=%d: invariant factors of M_N = %s" % (N, "table"), G["invM"] == e["M"])
        check("T2 N=%d: invariant factors of H_N = %s" % (N, "table"), G["invH"] == e["H"])
        check("T3 N=%d: invariant factors of R_N = %s" % (N, "table"), G["invR"] == e["R"])
        # independent index of pr(P): modulus from a nonsingular k x k minor of the first k columns
        fk = G["firstk"]
        sel, Dk = [], 0
        for i in range(n):
            if rank_q([fk[j] for j in sel + [i]]) == len(sel) + 1:
                sel.append(i)
            if len(sel) == k:
                break
        Dk = abs(bareiss_det([fk[j] for j in sel]))
        ordk = diag_mod(fk, Dk)
        idx = 1
        for o in ordk:
            idx *= o
        check("G3 N=%d: [Z^k : pr(P)] computed without the row reduction equals |det H_N|" % N,
              idx == G["detH"] and invariant_factors(ordk) == e["H"])
        # basis independence
        bas2 = unimodular_mix(bas, rng, 6 * n)
        D2 = build(N, p, bas2)[0]
        G2 = groups(D2, k)
        check("G4 N=%d: another basis of Lambda_N gives the same invariant factors and |det|" % N,
              G2 is not None and abs(bareiss_det(bas2)) == 12 * N and G2["invM"] == G["invM"]
              and G2["invH"] == G["invH"] and G2["invR"] == G["invR"] and G2["detM"] == G["detM"])
        # check (4): lattices
        if N == 25:
            lat = (G["detH"] == 1)
            check("C4 N=25: pr(P) = Z^3", lat)
        if N == 49:
            check("C4 N=49: pr(P) = {v : v0+v1+v2+v3 = 0 mod 2}",
                  all(sum(r) % 2 == 0 for r in fk) and G["detH"] == 2)
            control("C4n N=49: pr(P) = {v : v0+v1 = 0 mod 2}",
                    all((r[0] + r[1]) % 2 == 0 for r in fk) and G["detH"] == 2)
        if N == 121:
            lam = [20, 16, 6, 11, 21, 1]
            check("C4 N=121: pr(P) = {v : 20v0+16v1+6v2+11v3+21v4+v5 = 0 mod 25} (index 25, lambda_5 = 1)",
                  all(sum(a * b for a, b in zip(lam, r)) % 25 == 0 for r in fk) and G["detH"] == 25)
            lam_bad = [19, 16, 6, 11, 21, 1]
            control("C4n N=121: the same with 19 in place of 20",
                    all(sum(a * b for a, b in zip(lam_bad, r)) % 25 == 0 for r in fk))
            order_z0 = next(t for t in range(1, 26) if (20 * t) % 25 == 0)
            check("C4b N=121: Z_0 - Z_inf has coordinates e_0 (degree 55-55=0), order 5 in Z^6/pr(P)",
                  order_z0 == 5 and sizes[0] == 55 and n + 1 - k == 55)
            check("C4c N=121: for 1<=x<=5, Z_x - 10[1,0] (degree 0) generates Z^6/pr(P) = Z/25",
                  all(gcd(lam[x], 25) == 1 for x in range(1, 6)) and all(sizes[x] == 10 for x in range(1, 6)))
        # check (5)
        m1 = [1] * n
        exp_q = sum((Fr(N) * B(Fr(g, N)) / 2 for g in range(1, n + 1)), Fr(0))
        divrow = []
        for (kd, x, orb) in orbs:
            divrow.append(ord_closed(m1, kd, x, N, p))
        f = Fr(N - 1, 24)
        check("C5 N=%d: m=(1..1) in Lambda_N, exponent (1-N)/24, div(u_m) = ((N-1)/24)(Z_0 - Z_inf)" % N,
              in_Lambda(m1, N) and exp_q == Fr(1 - N, 24) and divrow[0] == f
              and all(v == 0 for v in divrow[1:k]) and all(v == -f for v in divrow[k:]))
        # check (3): Yang's Theorem A
        yv, b0ok, gprim = yang_theorem_A(N, p, 2)
        check("Y1 N=%d: p^(p-2) prod_{chi even, non-principal} B_{2,chi}/4 = |det R_N| [Yang2, Thm A]" % N,
              yv == G["detR"] and b0ok)
        control("Y1n N=%d: the same with p^(p-1)" % N, yv * p == G["detR"])
        b_pr = sum((Fr(N) * B(Fr(x, N)) for x in range(1, N) if gcd(x, N) == 1), Fr(0))
        control("Y2n N=%d: the same product including the principal character" % N, yv * b_pr / 4 == G["detR"])
        # further negative controls
        wrong_c = []
        for g in range(2, n + 1):
            cg = next(c for c in range(12 * N) if c % 12 == 1 and (c - g) % N == 0)
            r = [0] * n
            r[g - 1] = 1
            r[0] -= cg
            wrong_c.append(r)
        control("X1n N=%d: with c_g = g (not g^2) mod N all b_g lie in Lambda_N" % N,
                all(in_Lambda(b, N) for b in wrong_c))
        wrong_zx = all(sum((Fr(N, 2) * B(frac(Fr(x * g, N))) for g in range(1, n + 1)), Fr(0))
                       == ord_closed([1] * n, "Zx", x, N, p) for x in range(1, k))
        control("X2n N=%d: the orders at Z_x are given by the formula with d = N instead of d = p" % N, wrong_zx)
        M_wrong = [row[1:] for row in D]
        control("X3n N=%d: deleting the column of Z_0 instead of the last rational cusp gives |C^rat|" % N,
                abs(bareiss_det(M_wrong)) == G["detM"])
    # quoted numbers, check (2)
    if 25 in results and 49 in results and 121 in results:
        R25, R49, R121 = results[25], results[49], results[121]
        check("D1 |det M_25| = |det R_25| = 227555 = 5*71*641, |det H_25| = 1",
              R25["detM"] == R25["detR"] == 227555 == 5 * 71 * 641 and R25["detH"] == 1)
        check("D2 |det R_49| = 183286988174094298697 = 7^3*113*2437*1940454849859, |det H_49| = 2",
              R49["detR"] == 183286988174094298697 == 7 ** 3 * 113 * 2437 * 1940454849859 and R49["detH"] == 2)
        check("D3 |det R_121| = 11^5 nu, |det H_121| = 25", R121["detR"] == 11 ** 5 * nu and R121["detH"] == 25)
        check("D4 exact powers of 5: 5^1 in |det R_121|, 5^3 in |det M_121|",
              vp(R121["detR"], 5) == 1 and vp(R121["detM"], 5) == 3)
        check("D5 |det M_49| = 7 * 52367710906884085342 and C^rat(49)/C^inf(49) = Z/2",
              R49["detM"] == 7 * 52367710906884085342)
        control("D6 |det H_121| = 5", R121["detH"] == 5)
        control("D7 nu+1 is the last invariant factor of R_121", R121["invR"][-1] == nu + 1)
    check("P1 5, 71, 641, 7, 113, 2437 and 1940454849859 are prime (trial division)",
          all(is_prime_td(q) for q in (5, 71, 641, 7, 113, 2437, 1940454849859)))
    control("P2 1940454849859 is composite", not is_prime_td(1940454849859))
    check("P3 table entries: 52367710906884085342 = 2*26183855453442042671; 7*26183855453442042671 = det R_49",
          52367710906884085342 == 2 * 26183855453442042671
          and 7 * 26183855453442042671 == 183286988174094298697)
    # prime levels as controls of the method and of Yang's formula (k = 1)
    for p, h in ((11, 5), (13, 19), (17, 584), (19, 4383), (23, 408991)):
        N = p
        n = (N - 1) // 2
        bas = basis_appendix(N, n)
        built = build(N, p, bas)
        if built is None:
            check("Q0 N=%d" % N, False)
            continue
        D = built[0]
        G = groups(D, 1)
        yv, b0ok, _ = yang_theorem_A(N, p, 1)
        check("Q1 N=%d: same method at prime level: |C^rat| = |det M| = %d, H trivial, Yang's formula agrees"
              % (N, h), G is not None and G["detM"] == h and G["detH"] == 1 and yv == h)
    # the range of [Yang2, Table 1]
    check("R1 121 > 100 (beyond [Yang2, Table 1])", 121 > 100)

    bad = 0
    for name, ok in POS:
        print("[%s] %s" % ("ok  " if ok else "FAIL", name))
        bad += (not ok)
    for name, val in NEG:
        print("[%s] negative control rejected: %s" % ("ok  " if not val else "FAIL", name))
        bad += bool(val)
    if bad == 0 and POS and NEG:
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
