#!/usr/bin/env python3
"""Checker for hypothesis (H) of STATEMENT.md at level 2p.

Standard library only.  For a prime p = 3 mod 4 it computes, on H = H_1(X_0(2p), Z) (Manin symbols; the
group Gamma_0(2p)/+-1 has no elliptic element), the Hecke operators T_q modulo 4 and complex conjugation, and then:
  (i)   a set S of odd primes not dividing 2p such that the common kernel of the T_q, q in S, on H/2H has
        exactly four elements;
  (ii)  whether complex conjugation fixes that kernel pointwise;
  (iii) generators of W = { w in H/4H : 2 T_q w = 0 and T_q T_q' w = 0 for all q, q' in S } (the points killed by
        the square of the ideal (2, T_q : q in S));
  (iv)  for each d in {-1, -2, -2p}: the least odd prime r not dividing 2p, split in Q(sqrt d), with
        (T_r - 1 - r) W != 0;
  (v)   a consistency row for d = -p: the first split primes r and whether (T_r - 1 - r) W = 0 for each.
Usage: hyp2.py controls | hyp2.py primes P1 P2 ... | hyp2.py planted NAME
"""
import sys
from math import gcd


def fail(message):
    print("REFUSED: " + message)
    sys.exit(1)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def squarefree(n):
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


# ---- vectors modulo 4 as two bit planes (lo, hi): coefficient = lo + 2 hi ----

def add(x, y):
    return (x[0] ^ y[0], x[1] ^ y[1] ^ (x[0] & y[0]))


def neg(x):
    return (x[0], x[1] ^ x[0])


def scale(x, c):
    c %= 4
    if c == 0:
        return (0, 0)
    if c == 1:
        return x
    if c == 2:
        return (0, x[0])
    return neg(x)


def bits(x):
    out = []
    i = 0
    while x:
        low = x & -x
        out.append(low.bit_length() - 1)
        x ^= low
    return out


def popcount(x):
    return bin(x).count("1")


class Level:
    def __init__(self, N, planted=None):
        if N < 2 or not squarefree(N):
            fail("level not squarefree")
        self.N = N
        self.planted = planted
        self.cache = {}
        self.divisors = [d for d in range(1, N + 1) if N % d == 0]
        self.build_symbols()
        self.build_quotient()
        self.build_boundary()

    # canonical representative of a point (c : d) of the projective line over Z/N, N squarefree
    def norm(self, c, d):
        N = self.N
        c %= N
        d %= N
        key = (c, d)
        hit = self.cache.get(key)
        if hit is not None:
            return hit
        if gcd(gcd(c, d), N) != 1:
            fail("not a point of the projective line")
        if c == 0:
            rep = (0, 1)
        else:
            g = gcd(c, N)
            M = N // g
            c1 = c // g
            u = 1 if M == 1 else pow(c1 % M, -1, M)
            while gcd(u, N) != 1:
                u += M
            x = (u * d) % N % M if M > 1 else 0
            while gcd(x, g) != 1:
                x += M if M > 1 else 1
            rep = (g, x % N)
            # check: rep is proportional to (c, d) by a unit
            if (rep[0] * d - rep[1] * c) % N != 0:
                fail("normalisation is not proportional")
        self.cache[key] = rep
        return rep

    def build_symbols(self):
        N = self.N
        found = set()
        for g in self.divisors:
            for d in range(N):
                if gcd(gcd(g, d), N) == 1:
                    found.add(self.norm(g, d))
        expected = 1
        m = N
        q = 2
        while m > 1:
            if m % q == 0:
                expected *= q + 1
                m //= q
            else:
                q += 1
        if len(found) != expected:
            fail("wrong number of points on the projective line")
        self.symbols = sorted(found)
        self.index = dict((s, i) for i, s in enumerate(self.symbols))

    def build_quotient(self):
        # relations x + x.sigma = 0 and x + x.tau + x.tau^2 = 0, (c, d).sigma = (d, -c), (c, d).tau = (d, -c - d)
        n = len(self.symbols)
        rep = [None] * n      # symbol -> (variable, sign)
        variables = []
        for i, (c, d) in enumerate(self.symbols):
            if rep[i] is not None:
                continue
            j = self.index[self.norm(d, -c)]
            if j == i:
                fail("a symbol fixed by sigma: the group has an element of order two")
            rep[i] = (len(variables), 1)
            rep[j] = (len(variables), 3)
            variables.append(i)
        R = len(variables)
        expr = [(1 << v, 0) for v in range(R)]
        eliminated = [False] * R
        seen = [False] * n
        for i, (c, d) in enumerate(self.symbols):
            if seen[i]:
                continue
            j = self.index[self.norm(d, -c - d)]
            c2, d2 = self.symbols[j]
            k = self.index[self.norm(d2, -c2 - d2)]
            if j == i or k == i or j == k:
                fail("a symbol fixed by tau: the group has an element of order three")
            c3, d3 = self.symbols[k]
            if self.index[self.norm(d3, -c3 - d3)] != i:
                fail("tau does not have order three on symbols")
            seen[i] = seen[j] = seen[k] = True
            comb = (0, 0)
            for s in (i, j, k):
                v, sign = rep[s]
                comb = add(comb, scale(expr[v], sign))
            if comb == (0, 0):
                continue
            if comb[0] == 0:
                fail("a relation with no unit coefficient: the symbol module is not free modulo 4")
            f = bits(comb[0])[0]
            coefficient = 1 + 2 * ((comb[1] >> f) & 1)
            mask = ~(1 << f)
            rest = (comb[0] & mask, comb[1] & mask)
            replacement = scale(rest, 4 - coefficient)
            eliminated[f] = True
            for v in range(R):
                a = ((expr[v][0] >> f) & 1) + 2 * ((expr[v][1] >> f) & 1)
                if a:
                    cleared = (expr[v][0] & mask, expr[v][1] & mask)
                    expr[v] = add(cleared, scale(replacement, a))
        free = [v for v in range(R) if not eliminated[v]]
        for v in free:
            if expr[v] != (1 << v, 0):
                fail("a free variable is not free")
        position = dict((v, t) for t, v in enumerate(free))
        self.m = len(free)

        def compress(x):
            lo = 0
            hi = 0
            for b in bits(x[0]):
                lo |= 1 << position[b]
            for b in bits(x[1]):
                hi |= 1 << position[b]
            return (lo, hi)

        small = [compress(e) for e in expr]
        self.vec = [scale(small[rep[i][0]], rep[i][1]) for i in range(n)]
        self.free_symbols = [self.symbols[variables[v]] for v in free]
        for t, s in enumerate(self.free_symbols):
            if self.vec[self.index[s]] != (1 << t, 0):
                fail("free symbol does not map to a basis vector")
        cusps = len(self.divisors)
        genus2 = 2 + len(self.symbols) // 6 - cusps      # 2g = 2 + index/6 - cusps, no elliptic points
        if len(self.symbols) % 6 != 0:
            fail("index not divisible by six")
        self.n_expected = genus2
        if self.m != genus2 + cusps - 1:
            fail("rank of the symbol module is not 2g + cusps - 1")

    def symbol_vector(self, c, d):
        return self.vec[self.index[self.norm(c, d)]]

    def build_boundary(self):
        N = self.N
        m = self.m
        bd = []
        for (c, d) in self.free_symbols:
            row = dict((g, 0) for g in self.divisors)
            row[gcd(c, N)] += 1          # g(infinity) = a/c
            row[gcd(d, N) if d % N else N] -= 1   # g(0) = b/d
            bd.append(row)
        self.bd = bd
        self.plus = dict((g, 0) for g in self.divisors)
        self.minus = dict((g, 0) for g in self.divisors)
        for t, row in enumerate(bd):
            for g in self.divisors:
                if row[g] == 1:
                    self.plus[g] |= 1 << t
                elif row[g] == -1:
                    self.minus[g] |= 1 << t
                elif row[g] != 0:
                    fail("boundary coefficient out of range")
        # three free symbols whose boundaries form a spanning tree on the cusps
        parent = dict((g, g) for g in self.divisors)

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        pivots = []
        for t, row in enumerate(bd):
            ends = [g for g in self.divisors if row[g] != 0]
            if len(ends) != 2:
                continue
            a, b = find(ends[0]), find(ends[1])
            if a != b:
                parent[a] = b
                pivots.append(t)
        if len(pivots) != len(self.divisors) - 1:
            fail("no spanning tree of boundary symbols")
        self.pivots = pivots
        self.lam = {}
        choices = [[]]
        for _ in pivots:
            choices = [ch + [x] for ch in choices for x in (-1, 0, 1)] if len(pivots) <= 3 else None
            if choices is None:
                fail("more than four cusps: not implemented")
        for t, row in enumerate(bd):
            if t in pivots:
                continue
            hit = None
            for ch in choices:
                if all(sum(ch[k] * bd[pivots[k]][g] for k in range(len(pivots))) == row[g] for g in self.divisors):
                    if hit is not None:
                        fail("boundary decomposition not unique")
                    hit = ch
            if hit is None:
                fail("boundary not in the span of the tree")
            self.lam[t] = hit
        self.nonpivot = [t for t in range(m) if t not in pivots]
        self.n = len(self.nonpivot)
        if self.n != self.n_expected:
            fail("rank of the homology is not 2g")
        self.hpos = dict((t, i) for i, t in enumerate(self.nonpivot))

    def boundary(self, x):
        out = {}
        for g in self.divisors:
            value = popcount(x[0] & self.plus[g]) + 2 * popcount(x[1] & self.plus[g])
            value -= popcount(x[0] & self.minus[g]) + 2 * popcount(x[1] & self.minus[g])
            out[g] = value % 4
        return out

    def to_h(self, x):
        # x: a vector of the symbol module modulo 4 that must lie in the homology; its coordinates there
        if any(v != 0 for v in self.boundary(x).values()):
            fail("vector outside the homology")
        lo = 0
        hi = 0
        for b in bits(x[0]):
            if b in self.hpos:
                lo |= 1 << self.hpos[b]
        for b in bits(x[1]):
            if b in self.hpos:
                hi |= 1 << self.hpos[b]
        return (lo, hi)

    def on_homology(self, images):
        # images[t] = image of the free symbol t (vector modulo 4); returns the columns on the basis h_j
        cols = []
        for t in self.nonpivot:
            x = images[t]
            for k, pv in enumerate(self.pivots):
                x = add(x, scale(images[pv], -self.lam[t][k]))
            cols.append(self.to_h(x))
        return cols

    # {0, u/v} as a vector: sum over the convergents
    def zero_to(self, u, v):
        if v == 0:
            return self.symbol_vector(0, 1)
        if v < 0:
            u, v = -u, -v
        g = gcd(abs(u), v)
        u //= g
        v //= g
        total = self.symbol_vector(0, 1)       # k = -1
        q2, q1 = 1, 0                           # q_{-2}, q_{-1}
        a, b = u, v
        k = 0
        while b != 0:
            t = a // b
            a, b = b, a - t * b
            q0 = t * q1 + q2
            sign = -1 if k % 2 == 0 else 1      # (-1)^(k-1)
            total = add(total, self.symbol_vector(sign * q0, q1))
            q2, q1 = q1, q0
            k += 1
        return total

    def lift(self, c, d):
        N = self.N
        if c == 0:
            return (1, 0, 0, 1)
        dd = d
        while gcd(c, dd) != 1:
            dd += N
        # a*dd - b*c = 1
        a = pow(dd % c, -1, c) if c > 1 else 0
        b = (a * dd - 1) // c
        if a * dd - b * c != 1:
            fail("lift is not unimodular")
        return (a, b, c, dd)

    def hecke_images(self, q):
        if self.N % q == 0 or not is_prime(q):
            fail("Hecke index must be a prime not dividing the level")
        images = []
        for (c, d) in self.free_symbols:
            a, b, c2, d2 = self.lift(c, d)
            total = (0, 0)
            # T_q{b/d, a/c} is formed as the sum over the cosets of {0, image of a/c} - {0, image of b/d};
            # the terms {0, image of 0}, equal for the two endpoints, cancel and are never formed.
            for (u, v, sign) in ((a, c2, 1), (b, d2, 3)):      # {b/d, a/c} = {0, a/c} - {0, b/d}
                part = (0, 0)
                if v == 0:
                    for _ in range(q + 1):
                        part = add(part, self.zero_to(1, 0))
                else:
                    if self.planted != "hecke":
                        part = add(part, self.zero_to(q * u, v))
                    for j in range(q):
                        part = add(part, self.zero_to(u + j * v, q * v))
                total = add(total, scale(part, sign))
            images.append(total)
        for t, x in enumerate(images):
            got = self.boundary(x)
            for g in self.divisors:
                if got[g] != ((q + 1) * self.bd[t][g]) % 4:
                    fail("Hecke operator does not act by q + 1 on the boundary")
        return images

    def hecke(self, q):
        return self.on_homology(self.hecke_images(q))

    def conjugation(self):
        images = [self.symbol_vector(-c, d) for (c, d) in self.free_symbols]
        return self.on_homology(images)


def apply4(cols, x):
    out = (0, 0)
    for j in bits(x[0]):
        out = add(out, cols[j])
    for j in bits(x[1]):
        out = add(out, (0, cols[j][0]))
    return out


def apply2(cols, x):
    out = 0
    for j in bits(x):
        out ^= cols[j][0]
    return out


def kernel_within(cols, basis):
    # vectors in the span of basis (over F_2) killed by the operator modulo 2
    pivots = {}
    kernel = []
    for vec in basis:
        image = apply2(cols, vec)
        combo = vec
        while image:
            lead = image.bit_length() - 1
            if lead in pivots:
                image ^= pivots[lead][0]
                combo ^= pivots[lead][1]
            else:
                pivots[lead] = (image, combo)
                break
        if image == 0:
            kernel.append(combo)
    return kernel


def reduce_basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            lead = v.bit_length() - 1
            if lead in pivots:
                v ^= pivots[lead]
            else:
                pivots[lead] = v
                break
    return [pivots[k] for k in sorted(pivots)]


def nullspace(rows, width):
    # solutions x (bit masks of the given width) of rows . x = 0 over F_2
    pivots = {}
    for r in rows:
        while r:
            lead = r.bit_length() - 1
            if lead in pivots:
                r ^= pivots[lead]
            else:
                pivots[lead] = r
                break
    leads = sorted(pivots, reverse=True)
    # back substitution to reduced form
    for i, lead in enumerate(leads):
        for other in leads[:i]:
            if (pivots[other] >> lead) & 1:
                pivots[other] ^= pivots[lead]
    freecols = [c for c in range(width) if c not in pivots]
    out = []
    for fcol in freecols:
        x = 1 << fcol
        for lead in leads:
            if (pivots[lead] >> fcol) & 1:
                x |= 1 << lead
        out.append(x)
    for x in out:
        for r in rows:
            if popcount(r & x) % 2:
                fail("nullspace check failed")
    return out


def odd_primes(bound):
    return [q for q in range(3, bound) if is_prime(q)]


def split(d, r):
    return pow(d % r, (r - 1) // 2, r) == 1


def analyse(p, qbound=100, rbound=400, planted=None):
    N = 2 * p
    L = Level(N, planted)
    n = L.n
    hecke = {}

    def T(q):
        if q not in hecke:
            hecke[q] = L.hecke(q)
        return hecke[q]

    conj = L.conjugation()
    for j in range(n):
        if apply4(conj, apply4(conj, (1 << j, 0))) != (1 << j, 0):
            fail("conjugation is not an involution")
    K = [1 << j for j in range(n)]
    S = []
    chain = []
    for q in odd_primes(qbound):
        if N % q == 0:
            continue
        K2 = kernel_within(T(q), K)
        if len(K2) < len(K):
            if len(K) > 2 and len(K2) >= 2:
                S.append(q)
                K = K2
                chain.append((q, len(K)))
            elif len(K) > 2:
                chain.append((q, -len(K2)))     # would drop below two: not used
        if len(K) == 2 and len(S) >= 1 and q >= 31:
            break
    if len(K) != 2:
        return {"p": p, "ok": False, "why": "no set S with a kernel of order four (dimension %d)" % len(K), "S": S}
    if not S:
        # every T_q is zero modulo 2 on a space of dimension two: take the first admissible prime
        S = [q for q in odd_primes(qbound) if N % q][:1]
    K = reduce_basis(K)
    for q in S:
        for k in K:
            if apply2(T(q), k) != 0:
                fail("kernel vector not killed")
    moved = [k for k in K if apply2(conj, k) != k]
    # stays of order four under further primes (information only)
    stays = len(K)
    Kfull = K
    for q in odd_primes(qbound):
        if N % q == 0:
            continue
        Kfull = kernel_within(T(q), Kfull)
    stays = len(Kfull)
    # generators of W
    lifts = [(k, 0) for k in K]
    rows = []
    width = n + 2
    for q2 in S:
        a = []
        for kt in lifts:
            image = apply4(T(q2), kt)
            if image[0] != 0:
                fail("lift of a kernel vector not killed modulo 2")
            a.append(image[1])
        for q1 in S:
            A = T(q1)
            B = T(q2)
            # condition: T_q1 ( kappa_1 a_1 + kappa_2 a_2 + T_q2 u ) = 0 modulo 2; unknowns u (bits 0..n-1), kappa (bits n, n+1)
            ta = [apply2(A, a[0]), apply2(A, a[1])]
            comp = [apply2(A, B[j][0]) for j in range(n)]     # T_q1 T_q2 e_j modulo 2
            for bit in range(n):
                row = 0
                for j in range(n):
                    if (comp[j] >> bit) & 1:
                        row |= 1 << j
                if (ta[0] >> bit) & 1:
                    row |= 1 << n
                if (ta[1] >> bit) & 1:
                    row |= 1 << (n + 1)
                if row and planted != "layer":      # planted: the conditions T_q T_q' w = 0 are left out
                    rows.append(row)
    sols = nullspace(rows, width)
    gens = []
    for x in sols:
        w = (0, x & ((1 << n) - 1))
        for i in range(2):
            if (x >> (n + i)) & 1:
                w = add(w, lifts[i])
        gens.append(w)
    for kt in lifts:
        gens.append((0, kt[0]))
    for w in gens:
        for q1 in S:
            if apply4(T(q1), w)[0] != 0:
                fail("generator of W not killed by 2 T_q")
            for q2 in S:
                if apply4(T(q1), apply4(T(q2), w)) != (0, 0):
                    fail("generator of W not killed by T_q T_q'")
    reaches = set()
    for w in gens:
        reaches.add(w[0])
    reaches = reduce_basis(list(reaches))
    if len(reaches) != 2:
        # W does not surject onto the kernel: recorded, not an error
        pass

    def kills(r):
        cols = T(r)
        for w in gens:
            image = add(apply4(cols, w), scale(w, -(1 + r)))
            if image != (0, 0):
                return False
        return True

    witnesses = {}
    for d in (-1, -2, -2 * p):
        witnesses[d] = None
        for r in odd_primes(rbound):
            if N % r == 0 or not split(d, r):
                continue
            if not kills(r):
                witnesses[d] = r
                break
    control = []
    for r in odd_primes(rbound):
        if N % r == 0 or not split(-p, r):
            continue
        control.append((r, kills(r)))
        if len(control) == 6:
            break
    ok = (len(K) == 2 and len(moved) > 0 and all(witnesses[d] is not None for d in witnesses))
    return {"p": p, "ok": ok, "n": n, "S": S, "chain": chain, "moved": len(moved) > 0, "stays": stays, "korder": 2 ** len(K),
            "wgens": len(gens), "wreach": len(reaches), "witnesses": witnesses, "control": control}


def report(res):
    p = res["p"]
    if "why" in res:
        print("p=%d HYPOTHESIS_H=NOT_VERIFIED reason=%s S=%s" % (p, res["why"], res["S"]))
        return
    w = res["witnesses"]
    print("p=%d rank=%d S=%s kernel_order=%d conjugation_moves_kernel=%s kernel_dimension_under_all_T_q_below_100=%d "
          "W_generators=%d W_image_in_kernel_dimension=%d witness(-1)=%s witness(-2)=%s witness(-2p)=%s "
          "control(-p)=%s HYPOTHESIS_H=%s"
          % (p, res["n"], ",".join(map(str, res["S"])), res["korder"], "yes" if res["moved"] else "no", res["stays"],
             res["wgens"], res["wreach"], w[-1], w[-2], w[-2 * p],
             ";".join("%d:%s" % (r, "kills" if k else "DOES_NOT_KILL") for r, k in res["control"]),
             "HOLDS" if res["ok"] else "NOT_VERIFIED"))


def scalar_check(N, expected):
    L = Level(N)
    for q, value in expected:
        cols = L.hecke(q)
        for j in range(L.n):
            if cols[j] != scale((1 << j, 0), value):
                fail("level %d: T_%d is not the scalar %d modulo 4" % (N, q, value))
    print("control level=%d rank=%d scalars_modulo_4=%s PASS"
          % (N, L.n, ",".join("T_%d=%d" % (q, v % 4) for q, v in expected)))


def controls():
    # the two elliptic curves of conductor 11 and 14: coefficients of their newforms
    scalar_check(11, [(3, -1), (5, 1), (7, -2), (13, 4), (17, -2), (19, 0), (23, -1)])
    scalar_check(14, [(3, -2), (5, 0), (11, 0), (13, -4), (17, 6), (19, 2), (23, 0)])
    L = Level(46)
    t3, t5, t7 = L.hecke(3), L.hecke(5), L.hecke(7)
    conj = L.conjugation()
    for j in range(L.n):
        e = (1 << j, 0)
        if apply4(t3, apply4(t5, e)) != apply4(t5, apply4(t3, e)):
            fail("T_3 and T_5 do not commute at level 46")
        if apply4(t3, apply4(t7, e)) != apply4(t7, apply4(t3, e)):
            fail("T_3 and T_7 do not commute at level 46")
        if apply4(t5, apply4(t7, e)) != apply4(t7, apply4(t5, e)):
            fail("T_5 and T_7 do not commute at level 46")
        for name, t in (("T_3", t3), ("T_5", t5), ("T_7", t7)):
            if apply4(t, apply4(conj, e)) != apply4(conj, apply4(t, e)):
                fail(name + " does not commute with conjugation at level 46")
    print("control level=46 rank=%d commutation_of_T_3_T_5_T_7_and_conjugation PASS" % L.n)


def main(argv):
    if len(argv) >= 2 and argv[1] == "controls":
        controls()
        print("STATUS=PASS")
        return
    if len(argv) >= 3 and argv[1] == "primes":
        good = True
        for token in argv[2:]:
            if not token.isdigit():
                fail("not a number")
            p = int(token)
            if not is_prime(p) or p % 4 != 3:
                fail("this program treats primes p = 3 modulo 4 only")
            res = analyse(p)
            report(res)
            good = good and res["ok"]
        print("STATUS=%s" % ("ALL_HOLD" if good else "NOT_ALL"))
        return
    if len(argv) == 3 and argv[1] == "planted":
        if argv[2] == "elliptic":
            Level(10)
        elif argv[2] == "hecke":
            analyse(23, planted="hecke")
        elif argv[2] == "square":
            Level(18)
        elif argv[2] == "layer":
            analyse(31, planted="layer")
        else:
            fail("unknown planted case")
        print("ACCEPTED: a planted error was accepted")
        sys.exit(3)
    fail("usage")


if __name__ == "__main__":
    main(sys.argv)
