#!/usr/bin/env python3
"""check_ppower_appendix.py -- exact recomputation of the numbers quoted in the appendix
"The computation behind Proposition 14.9" (levels N = p^2 = 25, 49, 121).

Standard library only, exact integer and rational arithmetic, deterministic, no assert, fails closed (exit 1).

The script does not use check_ppower_index.py: the basis of Lambda_N, the enumeration of the cusps and of their
Galois orbits, the elimination and the method for the Smith normal forms are different.  The values printed by
check_ppower_index.py are compared with as constants (EXPECTED).

 (A1) Lambda_N = {m in Z^n : sum m_g = 0 mod 12, sum g^2 m_g = 0 mod N}, n = (N-1)/2, has index 12N in Z^n, and
      b_1 = 12N e_1, b_g = e_g - c_g e_1 (c_g = 1 mod 12, c_g = g^2 mod N, 0 <= c_g < 12N) is a basis.
 (A2) Cusps of Gamma_1(N): classes of the pairs (x, y) mod N with gcd(x, y, N) = 1 under (x, y) ~ +-(x + ky, y);
      Galois action [x, y] -> [x, y/t].  The orbits are Z_0 (p does not divide y; p(p-1)/2 cusps), Z_x
      (gcd(y, N) = p, x' = +-x mod p; p-1 cusps each; x = 1..(p-1)/2) and the p(p-1)/2 rational cusps [x, 0].
      The order (d/2) B({xg/d}), d = gcd(y, N), of E_g is well defined on cusps and constant on orbits.
 (A3) The n x (n+1) matrix D_N of the divisors of the u_b: integral, every row of degree 0.
 (A4) rank D_N = n, rank of the first k columns = k (k = (p+1)/2 non-rational orbits).
 (A5) Unimodular row reduction D_N -> (H *; 0 R'); |det M| = |det H| |det R|, where M is D_N without its last
      column (n x n), H is k x k, and R is R' without its last column ((n-k) x (n-k)).
 (A6) Smith normal forms of M, H, R: the largest invariant factor is |det| / gcd(entries of the adjugate); the
      other ones are found prime by prime from an elimination modulo q^E.  They agree with EXPECTED.
 (A7) The lattice spanned by the rows of the first k columns of D_N: all of Z^3 (N = 25); {sum v_i even}
      (N = 49); {20 v_0 + 16 v_1 + 6 v_2 + 11 v_3 + 21 v_4 + v_5 = 0 mod 25} (N = 121).  This is proved without
      a normal form: the functional vanishes on the rows, and the gcd of some k x k minors is the index.
 (A8) Class number formula: |det R| = p^(p-2) prod B_{2,chi}/4 over the even non-principal characters chi
      modulo p^2, B_{2,chi} = N sum_a chi(a) B(a/N).  The product is computed in two ways (group determinant
      divided by the factor of the principal character; norm from Q[T]/(1 + T + ... + T^(h-1))).
      Controls: the same routine gives 5 for N = 11 and 19 for N = 13.
 (A9) Factorisations and valuations quoted in the appendix.
 (A10) m = (1,...,1): in Lambda_N, exponent of q equal to (1-N)/24, divisor ((N-1)/24)(Z_0 - rational cusps).
 Negative controls:
 (N1) 12 e_1 and N e_1 are not in Lambda_N.
 (N2) with the size (p-1)/2 instead of p-1 for the orbits Z_x some row of D_N does not have degree 0.
 (N3) the Smith routine separates (Z/2)^2 from Z/4 and finds [2, 6, 12] for a disguised diagonal matrix.
 (N4) the functional with the coefficient 1 at Z_0 (instead of 20) does not vanish on the rows at N = 121;
      (1,0,...,0) is not in the lattice at N = 49 and N = 121.
 (N5) the class number formula with the exponent p-3 instead of p-2 does not give |det R|.
"""
import sys
from fractions import Fraction
from itertools import combinations
from math import gcd

FAIL = []

EXPECTED = {
    25: {"crat": [227555], "cinf": [227555], "quot": []},
    49: {"crat": [7, 52367710906884085342], "cinf": [7, 26183855453442042671], "quot": [2]},
    121: {"crat": [11, 121, 605,
                   806212523746336338419083589363490999138663847645385747758568203741591103115923975],
          "cinf": [11, 121, 121,
                   161242504749267267683816717872698199827732769529077149551713640748318220623184795],
          "quot": [25]},
}
FUNCTIONAL = {25: (1, [0, 0, 0]), 49: (2, [1, 1, 1, 1]), 121: (25, [20, 16, 6, 11, 21, 1])}


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)
    return bool(cond)


# ---------------------------------------------------------------- integer tools
def det_bareiss(M):
    A = [row[:] for row in M]
    n = len(A)
    if n == 0:
        return 1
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


def rank_int(M):
    A = [row[:] for row in M]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(r + 1, rows):
            if A[i][c] != 0:
                a, b = A[r][c], A[i][c]
                row = [a * y - b * x for x, y in zip(A[r], A[i])]
                g = 0
                for v in row:
                    g = gcd(g, v)
                if g > 1:
                    row = [v // g for v in row]
                A[i] = row
        r += 1
        if r == rows:
            break
    return r


def modinv(a, m):
    a %= m
    r0, r1, s0, s1 = m, a, 0, 1
    while r1:
        qt = r0 // r1
        r0, r1 = r1, r0 - qt * r1
        s0, s1 = s1, s0 - qt * s1
    if r0 != 1:
        return None
    return s0 % m


def vq(n, q):
    if n == 0:
        return None
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def factor_td(n, bound):
    """trial division by all integers up to bound: ([(prime, exponent)], cofactor)."""
    fs = []
    q = 2
    while q <= bound and q * q <= n:
        if n % q == 0:
            e = 0
            while n % q == 0:
                n //= q
                e += 1
            fs.append((q, e))
        q += 1 if q == 2 else 2
    if n > 1 and q * q > n:
        fs.append((n, 1))
        n = 1
    return fs, n


def is_prime_td(n):
    if n < 2:
        return False
    q = 2
    while q * q <= n:
        if n % q == 0:
            return False
        q += 1 if q == 2 else 2
    return True


def adjugate(A):
    """(d, X) with A X = d I and d != 0 (fraction-free Gauss-Jordan elimination), or None.
    The identity A X = d I is verified by multiplication, so that X = d A^(-1)."""
    n = len(A)
    W = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(A)]
    prev = 1
    for k in range(n):
        if W[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if W[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return None
            W[k], W[sw] = W[sw], W[k]
        pk = W[k][k]
        rk = W[k]
        for i in range(n):
            if i == k:
                continue
            f = W[i][k]
            ri = W[i]
            new = []
            for a, b in zip(ri, rk):
                num = pk * a - f * b
                if num % prev != 0:
                    return None
                new.append(num // prev)
            W[i] = new
        prev = pk
    d = prev
    if d == 0:
        return None
    X = [row[n:] for row in W]
    for i in range(n):
        for j in range(n):
            if W[i][j] != (d if i == j else 0):
                return None
    for i in range(n):
        ai = A[i]
        for j in range(n):
            s = 0
            for t in range(n):
                s += ai[t] * X[t][j]
            if s != (d if i == j else 0):
                return None
    return d, X


def local_exponents(A, q, E):
    """q-adic valuations of the invariant factors of the square integer matrix A, from an elimination over
    Z/q^E (needs E > v_q(det A)); None on failure."""
    mod = q ** E
    n = len(A)
    W = [[x % mod for x in row] for row in A]

    def val(x):
        if x == 0:
            return E
        v = 0
        while x % q == 0:
            x //= q
            v += 1
        return v

    exps = []
    for t in range(n):
        best = None
        for i in range(t, n):
            for j in range(t, n):
                v = val(W[i][j])
                if best is None or v < best[0]:
                    best = (v, i, j)
                if best[0] == 0:
                    break
            if best is not None and best[0] == 0:
                break
        if best is None:
            return None
        v, i0, j0 = best
        if v >= E:
            return None
        W[t], W[i0] = W[i0], W[t]
        if j0 != t:
            for row in W:
                row[t], row[j0] = row[j0], row[t]
        qv = q ** v
        u = W[t][t] // qv
        uinv = modinv(u, mod)
        if uinv is None:
            return None
        for i in range(t + 1, n):
            e = W[i][t]
            if e == 0:
                continue
            if e % qv != 0:
                return None
            c = (e // qv) * uinv % mod
            W[i] = [(a - c * b) % mod for a, b in zip(W[i], W[t])]
            if W[i][t] != 0:
                return None
        # the entries W[t][j], j > t, are multiples of q^v and can be cleared by column operations,
        # which do not change the rows below (their entries in column t are 0)
        for j in range(t + 1, n):
            if W[t][j] % qv != 0:
                return None
        exps.append(v)
    return exps


def invariant_factors(A):
    """invariant factors != 1 (ascending, each dividing the next) of Z^n / Z^n A, A square, det A != 0."""
    n = len(A)
    if n == 0:
        return []
    res = adjugate(A)
    if res is None:
        return None
    d, X = res
    D = abs(d)
    if D != abs(det_bareiss(A)):
        return None
    g = 0
    for row in X:
        for v in row:
            g = gcd(g, v)
    # g = gcd of the (n-1) x (n-1) minors, and the largest invariant factor is D / g
    if g == 0 or D % g != 0:
        return None
    top = D // g
    fs, cof = factor_td(g, 10 ** 6)
    if cof != 1:
        return None
    lower = [1] * (n - 1)
    for (q, _e) in fs:
        vD = vq(D, q)
        if vD is None:
            return None
        E = vD + 1
        ex = local_exponents(A, q, E)
        if ex is None or len(ex) != n or sum(ex) != E - 1:
            return None
        ex = sorted(ex)
        for i in range(n - 1):
            lower[i] *= q ** ex[i]
        if vq(top, q) != ex[n - 1]:
            return None
    prod = 1
    for v in lower:
        prod *= v
    if prod != g:
        return None
    inv = lower + [top]
    for i in range(n - 1):
        if inv[i + 1] % inv[i] != 0:
            return None
    return [v for v in inv if v != 1]


def product(xs):
    o = 1
    for x in xs:
        o *= x
    return o


# ---------------------------------------------------------------- the level N = p^2
def basis_lambda(N):
    n = (N - 1) // 2
    basis = []
    v = [0] * n
    v[0] = 12 * N
    basis.append(v)
    cs = [-1, -1]
    for g in range(2, n + 1):
        c = -1
        for t in range(12 * N):
            if t % 12 == 1 and t % N == (g * g) % N:
                c = t
                break
        cs.append(c)
        v = [0] * n
        if c >= 0:
            v[0] = -c
        v[g - 1] = 1
        basis.append(v)
    return n, basis, cs


def in_lambda(m, N):
    return sum(m) % 12 == 0 and sum((g + 1) ** 2 * m[g] for g in range(len(m))) % N == 0


def cusp_data(N):
    """classes of pairs under (x, y) ~ +-(x + ky, y), and the Galois orbits under [x, y] -> [x, y/t]."""
    cls = {}
    classes = []
    ok = True
    for x in range(N):
        for y in range(N):
            if gcd(gcd(x, y), N) != 1 or (x, y) in cls:
                continue
            members = set()
            for s in (1, -1):
                for k in range(N):
                    members.add(((s * (x + k * y)) % N, (s * y) % N))
            idx = len(classes)
            for mb in members:
                if mb in cls:
                    ok = False
                cls[mb] = idx
            classes.append(sorted(members))
    units = [t for t in range(1, N) if gcd(t, N) == 1]
    parent = list(range(len(classes)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for t in units:
        tinv = modinv(t, N)
        for idx, members in enumerate(classes):
            images = set(cls[(x, (tinv * y) % N)] for (x, y) in members)
            if len(images) != 1:
                ok = False
            j = min(images)
            a, b = find(idx), find(j)
            if a != b:
                parent[max(a, b)] = min(a, b)
    orbits = {}
    for idx in range(len(classes)):
        orbits.setdefault(find(idx), []).append(idx)
    return ok, classes, list(orbits.values())


def order_num(x, g, d):
    """12 d times the order (d/2) B({xg/d}) of E_g at a cusp [x, y] with gcd(y, N) = d."""
    r = (x * g) % d
    return 6 * r * r - 6 * r * d + d * d


def analyse(p):
    N = p * p
    tag = "N=%d" % N
    out = {"N": N}
    # ---- (A1)
    n, basis, cs = basis_lambda(N)
    t = 1
    while not (t % 12 == 0 and t % N == 0):
        t += 1
    check(t == 12 * N, "A1 %s: the image (1,1) of e_1 has order 12N" % tag)
    check(all(0 <= c < 12 * N for c in cs[2:]), "A1 %s: the integers c_g exist" % tag)
    check(len(basis) == n and all(in_lambda(b, N) for b in basis), "A1 %s: the vectors b_i lie in Lambda_N" % tag)
    check(abs(det_bareiss(basis)) == 12 * N, "A1 %s: det(b_1, ..., b_n) = 12N" % tag)
    e1 = [0] * n
    e1[0] = 12
    e2 = [0] * n
    e2[0] = N
    check(not in_lambda(e1, N) and not in_lambda(e2, N), "N1 %s: 12 e_1 and N e_1 are not in Lambda_N" % tag)
    print("A1 %s: n = %d, index of Lambda_N in Z^n = %d, c_2 = %d, c_3 = %d" % (tag, n, 12 * N, cs[2], cs[3]))
    # ---- (A2)
    ok, classes, orbits = cusp_data(N)
    check(ok, "A2 %s: classes and Galois action well defined" % tag)
    found = []
    for orb in orbits:
        ds = set()
        xs = set()
        for idx in orb:
            for (x, y) in classes[idx]:
                d = gcd(y, N)
                ds.add(d)
                xs.add(min(x % d, (-x) % d))
        if len(ds) != 1 or len(xs) != 1:
            check(False, "A2 %s: d and +-x mod d constant on a Galois orbit" % tag)
            continue
        d = ds.pop()
        x0 = xs.pop()
        constant = True
        for idx in orb:
            for (x, y) in classes[idx]:
                for g in range(1, n + 1):
                    if order_num(x, g, d) != order_num(x0, g, d):
                        constant = False
        check(constant, "A2 %s: the order of E_g is constant on the orbit (d, x) = (%d, %d)" % (tag, d, x0))
        found.append((d, x0, len(orb)))
    orbs = [(1, 0, p * (p - 1) // 2)] + [(p, x, p - 1) for x in range(1, (p - 1) // 2 + 1)]
    k = len(orbs)
    orbs += [(N, x, 1) for x in range(1, n + 1) if x % p]
    check(sorted(found) == sorted(orbs), "A2 %s: the Galois orbits are Z_0, the Z_x and the rational cusps" % tag)
    rho = len(orbs) - k
    check(len(orbs) == n + 1 and k == (p + 1) // 2 and rho == p * (p - 1) // 2, "A2 %s: numbers of orbits" % tag)
    check(sum(s for (_d, _x, s) in orbs) == len(classes), "A2 %s: the orbits contain all cusps" % tag)
    print("A2 %s: %d cusps, %d Galois orbits = n + 1; |Z_0| = %d; k - 1 = %d orbits Z_x of %d cusps; "
          "%d rational cusps; k = %d" % (tag, len(classes), len(orbs), orbs[0][2], k - 1, p - 1, rho, k))
    # ---- (A3)
    D = []
    integral = True
    degree0 = True
    degree0_wrong = True
    for b in basis:
        row = []
        for (d, x, _s) in orbs:
            o = sum(Fraction(b[g - 1] * order_num(x, g, d), 12 * d) for g in range(1, n + 1) if b[g - 1])
            if o.denominator != 1:
                integral = False
            row.append(o)
        if not integral:
            break
        row = [int(o) for o in row]
        if sum(o * orbs[j][2] for j, o in enumerate(row)) != 0:
            degree0 = False
        if sum(o * (orbs[j][2] // 2 if orbs[j][0] == p else orbs[j][2]) for j, o in enumerate(row)) != 0:
            degree0_wrong = False
        D.append(row)
    check(integral, "A3 %s: D_N is integral" % tag)
    check(degree0, "A3 %s: every row of D_N has degree 0" % tag)
    check(not degree0_wrong, "N2 %s: with the size (p-1)/2 for the orbits Z_x some row has degree != 0" % tag)
    if not integral:
        return None
    first = D[0]
    check(first[0] == N and all(first[x] == p * (6 * x * x - 6 * p * x + p * p) for x in range(1, k))
          and all(first[k + j] == 6 * x * x - 6 * N * x + N * N for j, (_d, x, _s) in enumerate(orbs[k:])),
          "A3 %s: the row of b_1 = 12N e_1 (N at Z_0, p(6x^2 - 6px + p^2) at Z_x, 6x^2 - 6Nx + N^2 at [x, 0])" % tag)
    print("A3 %s: D_N is %d x %d; row of b_1 at Z_0, Z_1, ...: %s; at [1,0], [2,0]: %d, %d; max |entry| = %d"
          % (tag, len(D), len(D[0]), first[:k], first[k], first[k + 1], max(abs(v) for r in D for v in r)))
    # ---- (A4)
    P = [r[:k] for r in D]
    M = [r[:-1] for r in D]
    rD = rank_int(D)
    rP = rank_int(P)
    check(rD == n and rP == k, "A4 %s: rank D_N = n and rank of the first k columns = k" % tag)
    print("A4 %s: rank D_N = %d, rank of the first k columns = %d" % (tag, rD, rP))
    # ---- (A5)
    rows = [r[:] for r in D]
    pivots = []
    for j in range(k):
        while True:
            nz = [i for i in range(len(rows)) if rows[i][j] != 0]
            if len(nz) <= 1:
                break
            nz.sort(key=lambda i: (abs(rows[i][j]), i))
            i0 = nz[0]
            for i in nz[1:]:
                qt = rows[i][j] // rows[i0][j]
                rows[i] = [u - qt * v for u, v in zip(rows[i], rows[i0])]
        nz = [i for i in range(len(rows)) if rows[i][j] != 0]
        if len(nz) != 1:
            check(False, "A5 %s: pivot in column %d" % (tag, j))
            return None
        pivots.append(rows.pop(nz[0]))
    H = [r[:k] for r in pivots]
    check(all(H[i][j] == 0 for i in range(k) for j in range(i)) and all(H[i][i] != 0 for i in range(k)),
          "A5 %s: H is upper triangular with non-zero diagonal" % tag)
    check(len(rows) == n - k and all(v == 0 for r in rows for v in r[:k]), "A5 %s: shape of the lower block" % tag)
    R = [r[k:-1] for r in rows]
    dM, dH, dR = abs(det_bareiss(M)), abs(det_bareiss(H)), abs(det_bareiss(R))
    check(dM != 0 and dM == dH * dR, "A5 %s: |det M| = |det H| |det R|" % tag)
    print("A5 %s: sizes M %dx%d, H %dx%d, R %dx%d" % (tag, len(M), len(M[0]), len(H), len(H[0]), len(R), len(R[0])))
    print("A5 %s: |det M| = %d" % (tag, dM))
    print("A5 %s: |det H| = %d" % (tag, dH))
    print("A5 %s: |det R| = %d" % (tag, dR))
    # ---- (A6)
    sM, sH, sR = invariant_factors(M), invariant_factors(H), invariant_factors(R)
    exp = EXPECTED[N]
    check(sM is not None and sM == exp["crat"], "A6 %s: Smith normal form of M (C^rat)" % tag)
    check(sH is not None and sH == exp["quot"], "A6 %s: Smith normal form of H (C^rat / C^infty)" % tag)
    check(sR is not None and sR == exp["cinf"], "A6 %s: Smith normal form of R (C^infty)" % tag)
    check(sM is not None and product(sM) == dM and sR is not None and product(sR) == dR
          and sH is not None and product(sH) == dH, "A6 %s: products of the invariant factors" % tag)
    print("A6 %s: invariant factors of M: %s" % (tag, sM))
    print("A6 %s: invariant factors of H: %s" % (tag, sH))
    print("A6 %s: invariant factors of R: %s" % (tag, sR))
    # ---- (A7)
    mod, w = FUNCTIONAL[N]
    vanish = all(sum(wi * vi for wi, vi in zip(w, r)) % mod == 0 for r in P)
    check(vanish, "A7 %s: the functional vanishes modulo %d on the rows" % (tag, mod))
    g = 0
    for wi in w:
        g = gcd(g, wi)
    check(mod == 1 or gcd(g, mod) == 1, "A7 %s: the functional is surjective onto Z/%d" % (tag, mod))
    mg = 0
    count = 0
    if n <= 24:
        for sub in combinations(range(n), k):
            mg = gcd(mg, det_bareiss([P[i] for i in sub]))
            count += 1
        how = "all %d minors" % count
    else:
        stride = 1
        while mg != mod and stride <= 9:
            for start in range(0, n - (k - 1) * stride):
                sub = [start + i * stride for i in range(k)]
                mg = gcd(mg, det_bareiss([P[i] for i in sub]))
                count += 1
                if mg == mod:
                    break
            stride += 1
        how = "%d minors of rows in arithmetic progression" % count
    check(mg == mod and dH == mod, "A7 %s: gcd of k x k minors = index = %d" % (tag, mod))
    print("A7 %s: index of the row lattice of the first k columns in Z^%d = %d (gcd of %s); functional %s mod %d"
          % (tag, k, mg, how, w, mod))
    if N == 121:
        wrong = [1] + w[1:]
        check(not all(sum(wi * vi for wi, vi in zip(wrong, r)) % mod == 0 for r in P),
              "N4 %s: the functional with coefficient 1 at Z_0 does not vanish on the rows" % tag)
    e0 = [1] + [0] * (k - 1)
    in_lattice = sum(wi * vi for wi, vi in zip(w, e0)) % mod == 0
    check(in_lattice == (N == 25), "N4 %s: (1,0,...,0) in the lattice only for N = 25" % tag)
    order_e0 = 1
    while (order_e0 * w[0]) % mod != 0:
        order_e0 += 1
    orders_zx = []
    for i in range(1, k):
        o = 1
        while (o * w[i]) % mod != 0:
            o += 1
        orders_zx.append(o)
    check(all(o == mod for o in orders_zx), "A7 %s: the class of every Z_x, x >= 1, generates Z^k / lattice" % tag)
    print("A7 %s: order of the class of Z_0 in Z^k / lattice = %d; orders of the classes of Z_1, ...: %s"
          % (tag, order_e0, orders_zx))
    # ---- (A10)
    ones = [1] * n
    expo = sum(Fraction(6 * g * g - 6 * g * N + N * N, 12 * N) for g in range(1, n + 1))
    row = []
    for (d, x, _s) in orbs:
        row.append(sum(Fraction(order_num(x, g, d), 12 * d) for g in range(1, n + 1)))
    c = Fraction(N - 1, 24)
    check(in_lambda(ones, N) and expo == -c and c.denominator == 1
          and row == [c] + [0] * (k - 1) + [-c] * rho,
          "A10 %s: (1,...,1) in Lambda_N, exponent (1-N)/24, divisor ((N-1)/24)(Z_0 - rational cusps)" % tag)
    print("A10 %s: div(u_(1,...,1)) = %d (Z_0 - sum of the rational cusps), exponent of q = %s" % (tag, c, expo))
    out.update({"n": n, "k": k, "rho": rho, "dM": dM, "dH": dH, "dR": dR, "sM": sM, "sH": sH, "sR": sR})
    return out


# ---------------------------------------------------------------- class number formula
def class_number(p, a, shift=0):
    """p^(L + shift) prod_{chi even, non-principal mod p^a} B_{2,chi}/4, L = p^(a-1) - 2a + 2; None on failure.
    For even chi, B_{2,chi}/4 = S(chi) = sum_{x in G} chi(x) w(x), G = (Z/N)^x/{+-1}, w(x) = (N/2) B({x/N})."""
    N = p ** a
    reps = [x for x in range(1, (N - 1) // 2 + 1) if x % p]
    h = len(reps)

    def red(x):
        x %= N
        return x if x <= N - x else N - x

    def w12(x):                      # 12 N w(x)
        r = x % N
        return 6 * r * r - 6 * N * r + N * N

    inv = {}
    for x in reps:
        for y in reps:
            if red(x * y) == 1:
                inv[x] = y
    if len(inv) != h:
        return None
    # (i) group determinant: det [w(x y^-1)] = prod over all characters of G of S(chi)
    W = [[w12(x * inv[y]) for y in reps] for x in reps]
    s1 = sum(w12(x) for x in reps)   # 12 N S(1)
    if s1 == 0:
        return None
    prod1 = Fraction(det_bareiss(W), (12 * N) ** h) / Fraction(s1, 12 * N)
    # (ii) G is cyclic; with a generator c and F(T) = sum_i w(c^i) T^i the product over the non-principal
    #      characters is the norm of F from Q[T]/(1 + T + ... + T^(h-1))
    gen = None
    for c in range(2, N):
        if c % p == 0:
            continue
        seen = set()
        y = 1
        for _i in range(h):
            seen.add(red(y))
            y = (y * c) % N
        if len(seen) == h:
            gen = c
            break
    if gen is None:
        return None
    f = []
    y = 1
    for _i in range(h):
        f.append(w12(y))
        y = (y * gen) % N
    cols = []
    for j in range(h - 1):
        v = [f[(i - j) % h] for i in range(h)]          # T^j F modulo T^h - 1
        cols.append([v[i] - v[h - 1] for i in range(h - 1)])
    mat = [[cols[j][i] for j in range(h - 1)] for i in range(h - 1)]
    prod2 = Fraction(det_bareiss(mat), (12 * N) ** (h - 1))
    if prod1 != prod2:
        return None
    L = p ** (a - 1) - 2 * a + 2 + shift
    return prod1 * Fraction(p) ** L


def main():
    # negative control (N3) for the Smith routine
    t1 = invariant_factors([[2, 0], [0, 2]])
    t2 = invariant_factors([[4, 0], [0, 1]])
    t3 = invariant_factors([[2, 6, 12], [0, 6, 12], [2, 6, 24]])
    t4 = invariant_factors([[1, 2], [2, 4]])
    check(t1 == [2, 2] and t2 == [4] and t3 == [2, 6, 12] and t4 is None,
          "N3: Smith routine on (Z/2)^2, Z/4, a disguised diag(2, 6, 12) and a singular matrix")
    print("N3: test matrices give %s, %s, %s, %s" % (t1, t2, t3, t4))
    res = {}
    for p in (5, 7, 11):
        r = analyse(p)
        if r is None:
            check(False, "analysis at N = %d" % (p * p))
            continue
        res[p * p] = r
    # ---- (A8)
    c11, c13 = class_number(11, 1), class_number(13, 1)
    check(c11 == 5 and c13 == 19, "A8: controls N = 11 (5) and N = 13 (19)")
    print("A8: class number formula at N = 11: %s, at N = 13: %s" % (c11, c13))
    for p in (5, 7, 11):
        N = p * p
        if N not in res:
            continue
        hN = class_number(p, 2)
        check(hN is not None and hN.denominator == 1 and hN == res[N]["dR"],
              "A8 N=%d: |det R| = p^(p-2) prod B_{2,chi}/4" % N)
        hbad = class_number(p, 2, shift=-1)
        check(hbad is not None and hbad != res[N]["dR"], "N5 N=%d: exponent p-3 does not give |det R|" % N)
        print("A8 N=%d: p^(p-2) prod B_{2,chi}/4 = %s" % (N, hN))
    # ---- (A9)
    if 25 in res:
        check(res[25]["dR"] == 227555 == 5 * 71 * 641 and all(is_prime_td(q) for q in (5, 71, 641))
              and res[25]["dM"] == 227555 and res[25]["dH"] == 1, "A9: 227555 = 5 * 71 * 641 with prime factors")
        print("A9 N=25: |det R| = |det M| = 227555 = 5 * 71 * 641")
    if 49 in res:
        big = 1940454849859
        check(res[49]["dR"] == 7 ** 3 * 113 * 2437 * big and all(is_prime_td(q) for q in (7, 113, 2437, big))
              and res[49]["dR"] == 183286988174094298697 and res[49]["dH"] == 2
              and res[49]["dM"] == 2 * res[49]["dR"], "A9: |det R_49| = 7^3 * 113 * 2437 * 1940454849859")
        print("A9 N=49: |det R| = 183286988174094298697 = 7^3 * 113 * 2437 * 1940454849859 (prime factors); "
              "|det M| = 2 |det R|")
    if 121 in res:
        r = res[121]
        c = EXPECTED[121]["cinf"][3]
        check(r["dR"] == 11 ** 5 * c and r["dM"] == 25 * r["dR"] and EXPECTED[121]["crat"][3] == 5 * c
              and len(str(c)) == 81, "A9: |det R_121| = 11^5 nu, |det M_121| = 25 |det R_121|, 81 digits")
        check(r["dH"] == 25 and vq(r["dR"], 5) == 1 and vq(r["dM"], 5) == 3 and vq(r["dR"], 11) == 7
              and vq(r["dM"], 11) == 7,
              "A9: valuations at 5 and 11 of the orders at N = 121")
        fs, cof = factor_td(c, 10 ** 6)
        check(fs == [(5, 1), (11, 2), (10429, 1)] and cof > 1 and is_prime_td(10429),
              "A9: nu = 5 * 11^2 * 10429 * nu', nu' without prime factor below 10^6")
        print("A9 N=121: nu = %d (%d digits); the last invariant factor of M is 5 nu" % (c, len(str(c))))
        print("A9 N=121: |det R| = 11^5 nu, |det M| = 25 * 11^5 nu; v_5 = %d and %d; v_11 = %d; "
              "nu = 5 * 11^2 * 10429 * nu', nu' = %d (no prime factor below 10^6)"
              % (vq(r["dR"], 5), vq(r["dM"], 5), vq(r["dR"], 11), cof))
    if FAIL:
        print("RESULT: FAIL (%d)" % len(FAIL))
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
