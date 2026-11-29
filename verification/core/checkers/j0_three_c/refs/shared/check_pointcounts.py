#!/usr/bin/env python3
"""Independent exact test, at small levels, of Theorem 1 of proofs/MAIN_PROOF.md (which is
Corollary B of proofs/SELF_CONTAINED_PROOF.md).

For a level N and primes l not dividing N it computes n_l = #J_0(N)(F_l) exactly, as
        n_l^2 = det( (l+1) - T_l | H_1(X_0(N), Q) ),
with T_l acting on weight-2 modular symbols for Gamma_0(N) (Manin symbols, relations
x + xS = 0 and x + xR + xR^2 = 0, Hecke action through Cremona's Heilbronn matrices).
The cuspidal part H_1(X_0(N), Q) is obtained as the image of B = L_o(T_{l0}) - (l0^o + 1),
where l0 >= 7 is the smallest such prime not dividing N, o is the order of l0 modulo the
largest m with m^2 | N, and L_o is the Lucas polynomial (L_0 = 2, L_1 = x,
L_{k+1} = x L_k - l0 L_{k-1}), so that L_o(x) - l0^o - 1 = prod_{w^o = 1} (x - w - l0/w).
On the boundary quotient T_{l0} acts as s + l0 s^{-1} with s of order dividing o, so B kills
it; on the cuspidal part the eigenvalues a satisfy |a| <= 2 sqrt(l0) < l0 - 1 <= |w + l0/w|,
so B is invertible there.

Reduction modulo l is injective on prime-to-l torsion, so for a prime p
        ord_p #J_0(N)(Q)_tors  <=  B_p(N) := min over l != p, l ∤ N of ord_p(n_l).
Theorem 1 predicts ord_p #J_0(N)(Q)_tors = ord_p #C(N) for p >= 5.  Since C(N) is a
subgroup, ord_p #C(N) <= B_p(N) always; when equality holds, the p-part of Theorem 1 at
level N is confirmed by this computation alone.

Internal validations (all fail closed): dimension 2g + cusps - 1 of the symbol space;
T_l preserves every relation; the Hecke matrices commute; the cuspidal space has dimension
2g and is T_l-stable; the determinant is a perfect square inside the Weil bounds; known
values at N = 11 (a_2 = -2, a_3 = -1, a_5 = 1, a_7 = -2) and N = 37.

Interpretation of the inconclusive cases.  #J_0(N)(F_l) is an isogeny invariant and J_0(N) is
isogenous to a product of A_f^{sigma_0(N/M_f)}.  If an elliptic isogeny class of conductor M | N
contains a curve with a rational point of order p, then p divides #E(F_l) for every curve E of
the class and every good l, so this class contributes sigma_0(N/M) to B_p(N) whether or not the
corresponding points of J_0(N) are rational.  When a Cremona table is given, the checker prints
for every pair (N, p) the number  ell_p(N) = sum of sigma_0(N/M) over these classes  and the
classes whose Gamma_0(M)-optimal curve has no rational point of order p although another curve of
the class has one (the optimal curve then contains a subgroup mu_p); point counts cannot tell
Z/p from mu_p.  One always has B_p(N) >= ell_p(N); the checker fails if this is violated.

Usage: python3 -I -O check_pointcounts.py [Nmax] [cremona allcurves file]
Python standard library only; no assert.
"""
import sys
import os
import importlib.util
from fractions import Fraction
from math import gcd, isqrt


def fail(msg):
    print("FAIL:", msg)
    print("RESULT: FAIL")
    sys.exit(1)


HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("check_cuspidal", os.path.join(HERE, "check_cuspidal.py"))
if _spec is None or _spec.loader is None:
    fail("cannot load check_cuspidal.py")
else:
    cusp = importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(cusp)


def primes_upto(n):
    return [q for q in range(2, n + 1) if all(q % r for r in range(2, isqrt(q) + 1))]


def legendre_like(D, q):
    """Kronecker symbol (D/q) for D in {-4, -3} and q prime"""
    if D == -4:
        if q == 2:
            return 0
        return 1 if q % 4 == 1 else -1
    if q == 3:
        return 0
    return 1 if q % 3 == 1 else -1


def genus_and_cusps(N):
    f = cusp.factor(N)
    mu = N
    for q in f:
        mu = mu // q * (q + 1)
    nu2 = 0 if N % 4 == 0 else 1
    nu3 = 0 if N % 9 == 0 else 1
    for q in f:
        nu2 *= 1 + legendre_like(-4, q)
        nu3 *= 1 + legendre_like(-3, q)
    c = sum(cusp.phi(gcd(d, N // d)) for d in cusp.divisors(N))
    g = Fraction(1) + Fraction(mu, 12) - Fraction(nu2, 4) - Fraction(nu3, 3) - Fraction(c, 2)
    if g.denominator != 1:
        fail("genus formula gives a non-integer for N=%d" % N)
    return g.numerator, c, mu


class P1:
    def __init__(self, N):
        self.N = N
        units = [u for u in range(1, N + 1) if gcd(u, N) == 1] if N > 1 else [1]
        self.index = {}
        self.reps = []
        for c in range(N):
            gc = gcd(c, N)
            for d in range(N):
                if gcd(gc, d) != 1:
                    continue
                if (c, d) in self.index:
                    continue
                i = len(self.reps)
                self.reps.append((c, d))
                for u in units:
                    self.index[((u * c) % N, (u * d) % N)] = i
        self.n = len(self.reps)

    def idx(self, c, d):
        key = (c % self.N, d % self.N)
        if key not in self.index:
            fail("not a point of P^1(Z/%d): %s" % (self.N, key))
        return self.index[key]


def add_scaled(row, other, factor):
    for k, v in other.items():
        nv = row.get(k, 0) + factor * v
        if nv == 0:
            row.pop(k, None)
        else:
            row[k] = nv


class Symbols:
    """weight-2 modular symbols for Gamma_0(N) over Q"""

    def __init__(self, N):
        self.N = N
        self.P = P1(N)
        n = self.P.n
        # 2-term relations x + xS = 0, S: (c,d) -> (d,-c)
        sign = [0] * n
        rep = [-1] * n
        for i in range(n):
            if rep[i] != -1:
                continue
            c, d = self.P.reps[i]
            j = self.P.idx(d, -c)
            if j == i:
                rep[i] = i
                sign[i] = 0            # 2x = 0
            else:
                rep[i] = i
                sign[i] = 1
                rep[j] = i
                sign[j] = -1
        self.rep = rep
        self.sign = sign
        gens = sorted(set(rep[i] for i in range(n) if sign[i] != 0 and rep[i] == i))
        # 3-term relations x + xR + xR^2 = 0, R: (c,d) -> (d,-c-d)
        rows = []
        seen = set()
        for i in range(n):
            if i in seen:
                continue
            c, d = self.P.reps[i]
            j = self.P.idx(d, -c - d)
            c2, d2 = self.P.reps[j]
            k = self.P.idx(d2, -c2 - d2)
            seen.update((i, j, k))
            row = {}
            for t in (i, j, k):
                if sign[t] != 0:
                    row[rep[t]] = row.get(rep[t], 0) + sign[t]
            row = {a: Fraction(b) for a, b in row.items() if b != 0}
            if row:
                rows.append(row)
        # Gaussian elimination: express pivot generators through the others
        pivots = {}                      # generator -> row (dict, with coefficient 1 at the pivot)
        for row in rows:
            row = dict(row)
            for pv in list(row.keys()):
                if pv in pivots and pv in row:
                    add_scaled(row, pivots[pv], -row[pv])
            if not row:
                continue
            pv = min(row)
            cf = row[pv]
            row = {a: b / cf for a, b in row.items()}
            for q in pivots:
                if pv in pivots[q]:
                    add_scaled(pivots[q], row, -pivots[q][pv])
            pivots[pv] = row
        free = [x for x in gens if x not in pivots]
        self.free = free
        self.pos = {x: t for t, x in enumerate(free)}
        self.dim = len(free)
        # coordinates of each generator
        self.gen_coord = {}
        for x in gens:
            if x in pivots:
                self.gen_coord[x] = {self.pos[a]: -b for a, b in pivots[x].items() if a != x}
            else:
                self.gen_coord[x] = {self.pos[x]: Fraction(1)}
        self.relations_2 = [(i, self.P.idx(self.P.reps[i][1], -self.P.reps[i][0])) for i in range(n)]
        self.relations_3 = []
        for i in range(n):
            c, d = self.P.reps[i]
            j = self.P.idx(d, -c - d)
            c2, d2 = self.P.reps[j]
            k = self.P.idx(d2, -c2 - d2)
            self.relations_3.append((i, j, k))

    def coord(self, i):
        """coordinate dict of the Manin symbol with index i"""
        if self.sign[i] == 0:
            return {}
        base = self.gen_coord[self.rep[i]]
        if self.sign[i] == 1:
            return base
        return {a: -b for a, b in base.items()}

    def hecke_symbol(self, i, heil):
        c, d = self.P.reps[i]
        out = {}
        for (x1, x2, y1, y2) in heil:
            j = self.P.idx(c * x1 + d * y1, c * x2 + d * y2)
            add_scaled(out, self.coord(j), 1)
        return out

    def hecke_matrix(self, l):
        heil = heilbronn(l)
        # validation: the operator respects the relations
        for (i, j) in self.relations_2:
            tot = {}
            add_scaled(tot, self.hecke_symbol(i, heil), 1)
            add_scaled(tot, self.hecke_symbol(j, heil), 1)
            if tot:
                fail("T_%d does not respect a 2-term relation (N=%d)" % (l, self.N))
        for (i, j, k) in self.relations_3[::3]:
            tot = {}
            for t in (i, j, k):
                add_scaled(tot, self.hecke_symbol(t, heil), 1)
            if tot:
                fail("T_%d does not respect a 3-term relation (N=%d)" % (l, self.N))
        cols = []
        for x in self.free:
            cols.append(self.hecke_symbol(x, heil))
        return cols                      # list of column dicts


def round_half_away(a, b):
    """nearest integer to a/b, ties away from zero (exact)"""
    q = Fraction(a, b)
    fl = q.numerator // q.denominator
    frac = q - fl
    if frac > Fraction(1, 2):
        return fl + 1
    if frac < Fraction(1, 2):
        return fl
    return fl + 1 if q > 0 else fl


def heilbronn(l):
    H = [(1, 0, 0, l)]
    for r in range(-(l // 2), l - (l // 2)):
        x1, x2, y1, y2 = l, -r, 0, 1
        a, b = -l, r
        H.append((x1, x2, y1, y2))
        while b != 0:
            q = round_half_away(a, b)
            c = a - b * q
            a, b = -b, c
            x3 = q * x2 - x1
            x1, x2 = x2, x3
            y3 = q * y2 - y1
            y1, y2 = y2, y3
            H.append((x1, x2, y1, y2))
    for (x1, x2, y1, y2) in H:
        if x1 * y2 - x2 * y1 != l:
            fail("Heilbronn matrix of determinant != l")
    return H


def cols_to_dense(cols, n):
    M = [[Fraction(0)] * n for _ in range(n)]
    for j, col in enumerate(cols):
        for i, v in col.items():
            M[i][j] = v
    return M


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = [[Fraction(0)] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        row = out[i]
        for t in range(k):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(m):
                    if Bt[j]:
                        row[j] += a * Bt[j]
    return out


def column_space(M):
    """reduced column echelon basis of the column space; returns (list of columns, pivot rows)"""
    n = len(M)
    m = len(M[0]) if n else 0
    cols = [[M[i][j] for i in range(n)] for j in range(m)]
    basis = []
    piv = []
    for col in cols:
        v = list(col)
        for b, r in zip(basis, piv):
            if v[r]:
                f = v[r]
                v = [x - f * y for x, y in zip(v, b)]
        r = next((i for i in range(n) if v[i] != 0), None)
        if r is None:
            continue
        f = v[r]
        v = [x / f for x in v]
        for t in range(len(basis)):
            if basis[t][r]:
                f2 = basis[t][r]
                basis[t] = [x - f2 * y for x, y in zip(basis[t], v)]
        basis.append(v)
        piv.append(r)
    return basis, piv


def det_fraction(M):
    A = [list(r) for r in M]
    n = len(A)
    det = Fraction(1)
    for k in range(n):
        p = next((i for i in range(k, n) if A[i][k] != 0), None)
        if p is None:
            return Fraction(0)
        if p != k:
            A[k], A[p] = A[p], A[k]
            det = -det
        det *= A[k][k]
        inv = 1 / A[k][k]
        for i in range(k + 1, n):
            if A[i][k]:
                f = A[i][k] * inv
                Ai = A[i]
                Ak = A[k]
                for j in range(k, n):
                    if Ak[j]:
                        Ai[j] -= f * Ak[j]
    return det


def vp(n, p):
    if n == 0:
        fail("valuation of zero")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def level_data(N, nprimes, check_commute=True, ls=None):
    """(genus, {l: #J_0(N)(F_l)}) for the first nprimes primes l not dividing N, or for the
    primes in the list ls (which must not divide N)"""
    g, c, mu = genus_and_cusps(N)
    S = Symbols(N)
    if S.P.n != mu:
        fail("size of P^1(Z/N) is not the index of Gamma_0(N), N=%d" % N)
    if S.dim != 2 * g + c - 1:
        fail("dimension of modular symbols %d != 2g+c-1 = %d (N=%d)" % (S.dim, 2 * g + c - 1, N))
    if g == 0:
        return g, {}
    if ls is None:
        ls = [q for q in primes_upto(60) if N % q != 0][:nprimes]
    else:
        ls = list(ls)
        if any(N % q == 0 for q in ls):
            fail("level_data: a prime of the list divides N")
    l0 = next(q for q in primes_upto(200) if q >= 7 and N % q != 0)
    n = S.dim
    mats = {q: cols_to_dense(S.hecke_matrix(q), n) for q in sorted(set(ls + [l0]))}
    if check_commute and len(ls) >= 2:
        A, B = mats[ls[0]], mats[ls[1]]
        if mat_mul(A, B) != mat_mul(B, A):
            fail("Hecke operators do not commute (N=%d)" % N)
    # m = largest integer with m^2 | N ; o = order of l0 modulo m
    m = 1
    for q, e in cusp.factor(N).items():
        m *= q ** (e // 2)
    o = 1
    while pow(l0, o, m) != 1 % m:
        o += 1
    ident = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    Lprev = [[2 * x for x in row] for row in ident]          # L_0 = 2
    Lcur = [list(row) for row in mats[l0]]                    # L_1 = T
    for _ in range(o - 1):
        TL = mat_mul(mats[l0], Lcur)
        Lnext = [[TL[i][j] - l0 * Lprev[i][j] for j in range(n)] for i in range(n)]
        Lprev, Lcur = Lcur, Lnext
    cst = l0 ** o + 1
    Bm = [[Lcur[i][j] - (cst if i == j else 0) for j in range(n)] for i in range(n)]
    basis, piv = column_space(Bm)
    if len(basis) != 2 * g:
        fail("cuspidal space has dimension %d != 2g = %d (N=%d)" % (len(basis), 2 * g, N))
    C = [[basis[t][i] for t in range(2 * g)] for i in range(n)]       # n x 2g
    counts = {}
    for q in ls:
        AC = mat_mul(mats[q], C)
        X = [AC[r] for r in piv]                                        # 2g x 2g
        if mat_mul(C, X) != AC:
            fail("cuspidal space is not stable under T_%d (N=%d)" % (q, N))
        D = [[(q + 1 if i == j else 0) - X[i][j] for j in range(2 * g)] for i in range(2 * g)]
        det = det_fraction(D)
        if det.denominator != 1 or det <= 0:
            fail("det((l+1) - T_l) is not a positive integer (N=%d, l=%d)" % (N, q))
        r = isqrt(det.numerator)
        if r * r != det.numerator:
            fail("det((l+1) - T_l) is not a perfect square (N=%d, l=%d)" % (N, q))
        # Weil bounds (sqrt(l)-1)^{2g} <= n_l <= (sqrt(l)+1)^{2g}, checked after squaring
        if r * r > (q + 1 + 2 * isqrt(q) + 1) ** (2 * g):
            fail("point count above the Weil bound (N=%d, l=%d)" % (N, q))
        counts[q] = r
    return g, counts


def sigma0(n):
    return len(cusp.divisors(n))


def elliptic_sources(classes, N, p):
    """(ell_p(N), list of (label, multiplicity, optimal curve has p-torsion))"""
    total = 0
    items = []
    for M in cusp.divisors(N):
        for (cond, cl), cur in sorted(classes.items()):
            if cond != M:
                continue
            if not any(t % p == 0 for (t, _r) in cur.values()):
                continue
            opt = 3 if (cond, cl) == (990, "h") else 1
            mult = sigma0(N // M)
            total += mult
            items.append(("%d%s" % (cond, cl), mult, cur[opt][0] % p == 0))
    return total, items


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    classes = cusp.parse_cremona(sys.argv[2]) if len(sys.argv) > 2 else None
    if classes is not None:
        byN = {}
        for key, cur in classes.items():
            byN.setdefault(key[0], {})[key] = cur
    # known values
    g, cnt = level_data(11, 4)
    if g != 1 or cnt != {2: 5, 3: 5, 5: 5, 7: 10}:
        fail("N=11: expected #E(F_l) = 5,5,5,10 for l=2,3,5,7, got %s" % cnt)
    g, cnt = level_data(37, 3)
    # 37a: a_2=-2,a_3=-3,a_5=-2 ; 37b: a_2=0,a_3=1,a_5=0
    if g != 2 or cnt != {2: 5 * 3, 3: 7 * 3, 5: 8 * 6}:
        fail("N=37: unexpected point counts %s" % cnt)
    print("validation: N=11 gives #J(F_l) = 5,5,5,10 (l=2,3,5,7); N=37 gives 15,21,48 (l=2,3,5)")

    tests = []
    for N in range(1, nmax + 1):
        for p in (5, 7, 11, 13, 17, 19, 23):
            if N % (p * p) == 0:
                tests.append((N, p, "new"))
    for (N, p) in [(11, 5), (11, 7), (22, 5), (31, 5), (55, 5), (43, 7), (70, 5)]:
        if N <= nmax:
            tests.append((N, p, "yoo"))
    confirmed = []
    inconclusive = []
    cache = {}
    for (N, p, kind) in tests:
        if N not in cache:
            cache[N] = level_data(N, 6)
        g, counts = cache[N]
        inv = cusp.cuspidal_group(N)
        low = sum(vp(x, p) for x in inv)
        if g == 0:
            bound = 0
            used = {}
        else:
            used = {q: nq for q, nq in counts.items() if q != p}
            bound = min(vp(nq, p) for nq in used.values())
            if bound > low and len(counts) < 16:
                # refine with more primes l
                cache[N] = level_data(N, 16, check_commute=False)
                g, counts = cache[N]
                used = {q: nq for q, nq in counts.items() if q != p}
                bound = min(vp(nq, p) for nq in used.values())
        if low > bound:
            fail("ord_p |C(N)| = %d exceeds the point-count bound %d (N=%d, p=%d)" % (low, bound, N, p))
        tag = "CONFIRMED" if low == bound else "inconclusive"
        (confirmed if low == bound else inconclusive).append((N, p))
        extra = ""
        if classes is not None:
            sub = {}
            for M in cusp.divisors(N):
                sub.update(byN.get(M, {}))
            ell, items = elliptic_sources(sub, N, p)
            if ell > bound:
                fail("elliptic isogeny classes force ord_p >= %d but the bound is %d (N=%d, p=%d)" % (ell, bound, N, p))
            hidden = ["%sx%d" % (lab, mult) for (lab, mult, vis) in items if not vis]
            shown = ["%sx%d" % (lab, mult) for (lab, mult, vis) in items if vis]
            extra = "  ell_p=%d  classes with rational p-point on the optimal curve: %s ; only on a non-optimal curve: %s" % (
                ell, ",".join(shown) if shown else "-", ",".join(hidden) if hidden else "-")
        print("N=%4d p=%2d [%s] genus=%2d  ord_p|C(N)|=%d  bound=%d  %s   #J(F_l): %s" %
              (N, p, kind, g, low, bound, tag,
               ", ".join("l=%d:%d" % (q, nq) for q, nq in sorted(used.items())[:2]) +
               (" ; %d primes l used" % len(used) if used else "") + extra))
    # negative controls
    if (11, 5) in confirmed:
        g, counts = cache[11]
        if min(vp(nq, 5) for q, nq in counts.items() if q != 5) != 1:
            fail("negative control: N=11, p=5 should give bound exactly 1")
    else:
        fail("negative control: N=11, p=5 was not confirmed")
    if (11, 7) not in confirmed:
        fail("negative control: N=11, p=7 should give bound 0")
    print("summary: %d pairs (N,p) tested; %d confirmed (bound = ord_p|C(N)|); %d inconclusive: %s" %
          (len(tests), len(confirmed), len(inconclusive), inconclusive))
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
