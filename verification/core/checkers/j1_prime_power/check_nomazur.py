#!/usr/bin/env python3
"""check_nomazur.py -- exact checks for proofs/J1_NO_MAZUR_PROOF.md (source checker suite).

Standard library only, exact integer arithmetic, no assert, fails closed (exit code 1).

 (M1) Numbers of homomorphisms SL_2(Z/2^f) -> Z/2^k for f = 3, 4 and k = 1, 2, 3: 2, 4, 4
      (the 2-primary characters form a cyclic group of order 4).
 (M2) Conjugation rule: for the homomorphism psi: SL_2(Z/8) -> Z/4 with psi(T) = 1 (i.e. the character of order 4
      with value i at T) and d = 1, 3, 5, 7:  psi(alpha_d^{-1} g alpha_d) = d psi(g) for all g.
 (M3) Statement (5): for p = 5, 7 the coinvariants H_1(Gamma(p), Z)_{PSL_2(F_p)} have 2-primary part Z/4:
      the numbers of homomorphisms to Z/2, Z/4, Z/8 are 2, 4, 4.  Computed from the Cayley 2-complex of PSL_2(F_p)
      for PSL_2(Z) = <s, r | s^2, r^3>: H_1 = cycles/boundaries in fundamental-cycle coordinates of a spanning tree,
      coinvariants = quotient by (h - 1) z, h in {s, r}.  Elimination over Z/2^40 with pivots of minimal valuation.
      Negative control: without the relations (h - 1) z the group H_1(Gamma(p), Z) is free (many homomorphisms).
 (M4) §2, choice of m: for p <= 23 and every c in F_2^Delta with odd sum there is m = c mod 2 with 3 | sum m,
      p | sum k^2 m_k, and then sum m is odd.
"""
import sys

FAIL = []
K = 40
MOD = 1 << K


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)


def mat_mul(A, B, m):
    return ((A[0] * B[0] + A[1] * B[2]) % m, (A[0] * B[1] + A[1] * B[3]) % m,
            (A[2] * B[0] + A[3] * B[2]) % m, (A[2] * B[1] + A[3] * B[3]) % m)


def generate(gens, m, proj):
    ident = proj((1, 0, 0, 1))
    idx = {ident: 0}
    order = [ident]
    i = 0
    while i < len(order):
        g = order[i]
        i += 1
        for x in gens:
            h = proj(mat_mul(g, x, m))
            if h not in idx:
                idx[h] = len(order)
                order.append(h)
    return order, idx


def homs(M, q):
    """list of homomorphisms SL_2(Z/M) -> Z/q as (elements, index, values)."""
    S = (0, M - 1, 1, 0)
    T = (1, 1, 0, 1)
    elems, idx = generate([S, T], M, lambda A: A)
    out = []
    for xs in range(q):
        for xt in range(q):
            val = [-1] * len(elems)
            val[0] = 0
            stack = [0]
            good = True
            while stack and good:
                g = stack.pop()
                for (X, x) in ((S, xs), (T, xt)):
                    h = idx[mat_mul(elems[g], X, M)]
                    v = (val[g] + x) % q
                    if val[h] == -1:
                        val[h] = v
                        stack.append(h)
                    elif val[h] != v:
                        good = False
                        break
            if good:
                out.append((xs, xt, val))
    return elems, idx, out


def val2(x):
    if x == 0:
        return K
    v = 0
    while x % 2 == 0:
        x //= 2
        v += 1
    return v


def two_part_homs(rows, ncols):
    """rows: list of dicts col -> int.  Returns the valuations of the invariant factors over Z_(2) and the rank."""
    rows = [{c: v % MOD for c, v in r.items() if v % MOD} for r in rows]
    rows = [r for r in rows if r]
    vals = []
    used_cols = set()
    while rows:
        best = None
        for i, r in enumerate(rows):
            for c, v in r.items():
                w = val2(v)
                if best is None or w < best[0]:
                    best = (w, i, c)
                    if w == 0:
                        break
            if best is not None and best[0] == 0:
                break
        w, pi, pc = best
        if w >= K:
            return None, None
        piv = rows.pop(pi)
        vals.append(w)
        used_cols.add(pc)
        pv = piv[pc] >> w
        pinv = pow(pv, -1, MOD)
        new_rows = []
        for r in rows:
            if pc in r:
                f = ((r[pc] >> w) * pinv) % MOD  # r[pc] = f * piv[pc] mod 2^K (valuation of r[pc] >= w)
                for c, v in piv.items():
                    nv = (r.get(c, 0) - f * v) % MOD
                    if nv:
                        r[c] = nv
                    elif c in r:
                        del r[c]
            if r:
                new_rows.append(r)
        rows = new_rows
        # column elimination is not needed for the invariant factors only if the pivot has minimal valuation in the
        # whole remaining matrix: then all entries of the pivot row are divisible by 2^w, and clearing the pivot row
        # by column operations does not change the other rows' columns outside pc.  We emulate it by deleting pc.
    return vals, len(vals)


def coinvariants(p, with_action=True):
    S = (0, p - 1, 1, 0)
    T = (1, 1, 0, 1)
    R = mat_mul(S, T, p)

    def proj(A):
        B = tuple((-x) % p for x in A)
        return A if A <= B else B
    elems, idx = generate([S, T], p, proj)
    n = len(elems)
    Sn, Rn = proj(S), proj(R)
    nxt = {0: [idx[proj(mat_mul(g, Sn, p))] for g in elems], 1: [idx[proj(mat_mul(g, Rn, p))] for g in elems]}
    # edges: (g, x) -> id = x * n + g ; tail g, head nxt[x][g]
    parent = [None] * n  # (edge id, sign): sign +1 if edge goes parent -> child
    seen = [False] * n
    seen[0] = True
    queue = [0]
    tree = set()
    while queue:
        g = queue.pop(0)
        for x in (0, 1):
            h = nxt[x][g]
            if not seen[h]:
                seen[h] = True
                parent[h] = (x * n + g, +1, g)
                tree.add(x * n + g)
                queue.append(h)
        # also traverse edges backwards (edges into g)
    # make sure the tree spans (graph is strongly connected, forward BFS suffices)
    if not all(seen):
        return None
    nontree = [e for e in range(2 * n) if e not in tree]
    col = {e: i for i, e in enumerate(nontree)}

    def path_to_root(g):
        """chain (dict edge -> coeff) of the tree path from the root to g."""
        ch = {}
        while parent[g] is not None:
            e, sgn, par = parent[g]
            ch[e] = ch.get(e, 0) + sgn
            g = par
        return ch

    root_path = [path_to_root(g) for g in range(n)]

    def fund_cycle(e):
        x, g = divmod(e, n)
        h = nxt[x][g]
        ch = {e: 1}
        for ee, c in root_path[g].items():
            ch[ee] = ch.get(ee, 0) + c
        for ee, c in root_path[h].items():
            ch[ee] = ch.get(ee, 0) - c
        return {ee: c for ee, c in ch.items() if c}

    def coords(chain):
        return {col[e]: c for e, c in chain.items() if e in col and c}

    rows = []
    for g in range(n):
        ch = {}
        for e in (g, nxt[0][g]):
            ch[e] = ch.get(e, 0) + 1
        rows.append(coords(ch))
        ch = {}
        g1 = nxt[1][g]
        g2 = nxt[1][g1]
        for e in (n + g, n + g1, n + g2):
            ch[e] = ch.get(e, 0) + 1
        rows.append(coords(ch))
    if with_action:
        for H in (Sn, Rn):
            left = [idx[proj(mat_mul(H, g, p))] for g in elems]
            for e in nontree:
                z = fund_cycle(e)
                hz = {}
                for ee, c in z.items():
                    x, g = divmod(ee, n)
                    e2 = x * n + left[g]
                    hz[e2] = hz.get(e2, 0) + c
                for ee, c in z.items():
                    hz[ee] = hz.get(ee, 0) - c
                rows.append(coords(hz))
    return rows, len(nontree), n


def main():
    # (M1)
    for f in (3, 4):
        M = 1 << f
        for k, expected in ((1, 2), (2, 4), (3, 4)):
            _, _, hs = homs(M, 1 << k)
            check(len(hs) == expected, "M1: #Hom(SL_2(Z/%d), Z/%d) = %d, expected %d" % (M, 1 << k, len(hs), expected))
    print("M1 ok")
    # (M2)
    elems, idx, hs = homs(8, 4)
    psi = [h for h in hs if h[1] == 1]
    check(len(psi) == 1, "M2: unique character with psi(T) = 1 in Z/4")
    if psi:
        val = psi[0][2]
        neg = False
        for d in (1, 3, 5, 7):
            dinv = pow(d, -1, 8)
            for i, g in enumerate(elems):
                gc = (g[0], (g[1] * d) % 8, (g[2] * dinv) % 8, g[3])
                check(val[idx[gc]] == (d * val[i]) % 4, "M2: conjugation rule d=%d" % d)
                if d == 3 and val[idx[gc]] != val[i]:
                    neg = True
        check(neg, "M2 negative control: the rule psi(alpha_3^-1 g alpha_3) = psi(g) should fail")
        check((2 * val[idx[(7, 0, 0, 7)]]) % 4 == 0 and val[idx[(7, 0, 0, 7)]] == 2, "M2: psi(-1) = -1")
    print("M2 ok")
    # (M3)
    for p in (5, 7):
        rows, ncols, n = coinvariants(p)
        vals, rk = two_part_homs(rows, ncols)
        check(vals is not None and rk == ncols, "M3: coinvariants finite at p=%d" % p)
        if vals is not None:
            counts = []
            for k in (1, 2, 3):
                c = 1
                for v in vals:
                    c *= 2 ** min(k, v)
                c *= 2 ** (k * (ncols - rk))
                counts.append(c)
            check(counts == [2, 4, 4], "M3: homs of coinvariants to Z/2, Z/4, Z/8 at p=%d: %s" % (p, counts))
            print("p=%d: |PSL_2|=%d, %d fundamental cycles, 2-adic invariant factors %s -> homs %s"
                  % (p, n, ncols, sorted(v for v in vals if v), counts))
        rows0, ncols0, _ = coinvariants(p, with_action=False)
        vals0, rk0 = two_part_homs(rows0, ncols0)
        check(vals0 is not None and ncols0 - rk0 == 1 + n // 6, "M3 control: rank of H_1(Gamma(%d), Z) = 1 + |G|/6" % p)
    print("M3 ok")
    # (M4)
    for p in (5, 7, 11, 13, 17, 19, 23):
        half = (p - 1) // 2
        for bits in range(1 << half):
            if bin(bits).count("1") % 2 == 0:
                continue
            c = [(bits >> k) & 1 for k in range(half)]
            found = False
            for x1 in range(3 * p):
                if found:
                    break
                for x2 in range(3 * p):
                    m = c[:]
                    m[0] += 2 * x1
                    m[1] += 2 * x2
                    if sum(m) % 3 == 0 and sum((k + 1) ** 2 * m[k] for k in range(half)) % p == 0:
                        check(sum(m) % 2 == 1, "M4: sum m odd")
                        found = True
                        break
            check(found, "M4: m exists for p=%d" % p)
    print("M4 ok")
    if FAIL:
        print("RESULT: FAIL (%d)" % len(FAIL))
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
