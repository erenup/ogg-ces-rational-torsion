#!/usr/bin/env python3
"""check_l3.py -- exact checks for proofs/J1_L3_PROOF.md (source checker suite).

Standard library only, exact integer arithmetic, no assert, fails closed (exit code 1).

 (T1) #Hom(SL_2(Z/3^f), Z/3) = #Hom(SL_2(Z/3^f), Z/9) = 3 for f = 1, 2, 3;  #Hom(SL_2(Z/M), Z/3) = 1 for M = 2, 4, 5, 7.
 (T2) For p = 5, 7 the coinvariants H_1(Gamma(p), Z)_{PSL_2(F_p)} have 3-primary part Z/3: the numbers of
      homomorphisms to Z/3 and Z/9 are 3 and 3 (statement (3) of the proof file at these levels).
      Elimination over Z/3^30 with pivots of minimal valuation.  Control: rank of H_1(Gamma(p), Z) is 1 + |G|/6.
 (T3) Lemma 3.1: for p <= 23, every c of sum 0 mod 3 (sampled) lifts to m with 12 | sum m, p | sum k^2 m_k; and
      mu = x e_1 + y e_2 with x + y = 4, p | x + 4y exists.
 (T4) Proposition 2.1: for p <= 19 and every c with sum != 0 mod 3 there is m = c mod 3 with 4 | sum m,
      p | sum k^2 m_k; then 3 does not divide sum m.
"""
import sys
import random

FAIL = []
ELL = 3
K = 30
MOD = ELL ** K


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


def val_l(x):
    if x == 0:
        return K
    v = 0
    while x % ELL == 0:
        x //= ELL
        v += 1
    return v


def invariant_valuations(rows):
    """valuations of the invariant factors over Z_(ELL) of the matrix with the given sparse rows, and the rank."""
    rows = [{c: v % MOD for c, v in r.items() if v % MOD} for r in rows]
    rows = [r for r in rows if r]
    vals = []
    while rows:
        best = None
        for i, r in enumerate(rows):
            for c, v in r.items():
                w = val_l(v)
                if best is None or w < best[0]:
                    best = (w, i, c)
            if best is not None and best[0] == 0:
                break
        w, pi, pc = best
        if w >= K:
            return None, None
        piv = rows.pop(pi)
        vals.append(w)
        pinv = pow(piv[pc] // ELL ** w, -1, MOD)
        new_rows = []
        for r in rows:
            if pc in r:
                f = ((r[pc] // ELL ** w) * pinv) % MOD
                for c, v in piv.items():
                    nv = (r.get(c, 0) - f * v) % MOD
                    if nv:
                        r[c] = nv
                    elif c in r:
                        del r[c]
            if r:
                new_rows.append(r)
        rows = new_rows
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
    # (T1)
    for f in (1, 2, 3):
        for q in (3, 9):
            _, _, hs = homs(3 ** f, q)
            check(len(hs) == 3, "T1: #Hom(SL_2(Z/%d), Z/%d) = %d, expected 3" % (3 ** f, q, len(hs)))
    for M in (2, 4, 5, 7):
        _, _, hs = homs(M, 3)
        check(len(hs) == 1, "T1: #Hom(SL_2(Z/%d), Z/3) = %d, expected 1" % (M, len(hs)))
    print("T1 ok")
    # (T2)
    for p in (5, 7):
        rows, ncols, n = coinvariants(p)
        vals, rk = invariant_valuations(rows)
        check(vals is not None and rk == ncols, "T2: coinvariants finite at p=%d" % p)
        if vals is not None:
            counts = []
            for k in (1, 2):
                c = 1
                for v in vals:
                    c *= ELL ** min(k, v)
                c *= ELL ** (k * (ncols - rk))
                counts.append(c)
            check(counts == [3, 3], "T2: homs of coinvariants to Z/3, Z/9 at p=%d: %s" % (p, counts))
            print("p=%d: 3-adic invariant factors %s -> homs %s" % (p, sorted(v for v in vals if v), counts))
        rows0, ncols0, _ = coinvariants(p, with_action=False)
        vals0, rk0 = invariant_valuations(rows0)
        check(vals0 is not None and ncols0 - rk0 == 1 + n // 6, "T2 control: rank of H_1(Gamma(%d), Z)" % p)
    print("T2 ok")
    # (T3), (T4)
    rng = random.Random(33)
    for p in (5, 7, 11, 13, 17, 19, 23):
        half = (p - 1) // 2
        sq = [(k + 1) ** 2 for k in range(half)]
        mu = None
        for y in range(-2 * p, 2 * p):
            x = 4 - y
            if (x + 4 * y) % p == 0:
                mu = (x, y)
                break
        check(mu is not None, "T3: mu exists at p=%d" % p)
        for trial in range(200):
            c = [rng.randint(0, 2) for _ in range(half)]
            s0 = sum(c) % 3
            target_units = (12, 3) if s0 == 0 else (4, 3)
            found = False
            for x1 in range(4 * p):
                if found:
                    break
                for x2 in range(4 * p):
                    m = c[:]
                    m[0] += 3 * x1
                    m[1] += 3 * x2
                    if sum(m) % target_units[0] == 0 and sum(sq[k] * m[k] for k in range(half)) % p == 0:
                        found = True
                        if s0 != 0:
                            check(sum(m) % 3 != 0, "T4: 3 does not divide sum m")
                        break
            check(found, "T3/T4: m exists at p=%d (sum c = %d mod 3)" % (p, s0))
        # negative control: a lift of c with sum != 0 mod 3 never satisfies 12 | sum m
        c = [1] + [0] * (half - 1)
        bad = any((sum(c) + 3 * (x1 + x2)) % 12 == 0 for x1 in range(12) for x2 in range(12))
        check(not bad, "T3 negative control at p=%d" % p)
    print("T3, T4 ok")
    if FAIL:
        print("RESULT: FAIL (%d)" % len(FAIL))
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
