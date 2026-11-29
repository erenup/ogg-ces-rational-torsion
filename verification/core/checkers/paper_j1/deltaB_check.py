#!/usr/bin/env python3
"""Exact checks for the revised J_1 text (Sections 13-14 of "Rational torsion of modular Jacobians").

Covers:
  A  generalized Dedekind eta functions E_g: effect of the choice of representatives (sign only),
     factors 1-q^n with n>=1 for 0<g<N, leading exponent N B(g/N)/2 only for 0<g<N;
  B  Lemma 14.6: exponent identity, integrality of (S2-N S1)/2, and
     "exponent in Z  <=>  N | S2 and 12 | S0" (so the order at [0,1] is not needed);
  C  cusps of Gamma_1(N) and G_Q-orbits (brute force by union-find), orbit count (14.3),
     rational cusps, the number k of non-rational orbits; N = 20, 21 compared with the
     cusp scheme of [DEHMZ, Lemma 2.8];
  D  N = 49: m=(1,...,1) in Lambda_49, eta(z)/eta(49z) = u_m exactly (power series), (Lig),
     genus, ramification, div(u_m) = 2(Z_0 - Z_inf), every rational cusp above infinity;
  E  arithmetic of the table entries used at N = 20, 21, 25, 49;
  F  Section 13: independence of the sign of u_m in every statement that involves u_m;
  G  Lemma 14.5: the indices 1, 2, p^(a-1) lie in the fixed range of representatives.

Standard library only, integer and Fraction arithmetic, no assert, deterministic.
Exit status 0 iff every positive check holds and every negative control is rejected.
"""
import sys
from fractions import Fraction as Fr
from math import gcd

POS = []
NEG = []


def check(name, cond):
    POS.append((name, bool(cond)))


def control(name, cond):
    """cond is the truth value of a WRONG claim; the control passes iff cond is False."""
    NEG.append((name, bool(cond)))


def B(x):
    return x * x - x + Fr(1, 6)


def frac(x):
    x = Fr(x)
    return x - (x.numerator // x.denominator)


def phi(n):
    r, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            r -= r // p
        p += 1
    if m > 1:
        r -= r // m
    return r


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


# ---------------------------------------------------------------- A: E_g and representatives

def E_normal(g, N, K):
    """Write E_g = sign * q^expo * prod_{k in pos} (1-q^k) * (factors with k > K),
    moving the finitely many factors 1-q^k with k<0 to the front by 1-q^k = -q^k (1-q^{-k}).
    Returns (sign, expo, sorted list of the positive k <= K)."""
    if g % N == 0:
        raise ValueError("N | g")
    expo = Fr(N) * B(Fr(g, N)) / 2
    sign = 1
    pos = []
    nmax = (K + 2 * abs(g)) // N + 3
    for n in range(1, nmax + 1):
        for k in ((n - 1) * N + g, n * N - g):
            if k == 0:
                raise ValueError("zero exponent")
            if k < 0:
                sign = -sign
                expo += k
                pos.append(-k)
            elif k <= K:
                pos.append(k)
    pos.sort()
    return sign, expo, pos


def rep0(g, N):
    """the representative of +-g in 1..(N-1)/2"""
    r = g % N
    return r if r <= (N - 1) // 2 else N - r


def partA():
    for N in (5, 7, 11, 13, 25, 49, 121, 125):
        K = 8 * N
        ok_rep, ok_pos, ok_sign_shift, ok_fixed = True, True, True, True
        for g in range(-3 * N, 3 * N + 1):
            if g % N == 0:
                continue
            s, e, pos = E_normal(g, N, K)
            g0 = rep0(g, N)
            s0, e0, pos0 = E_normal(g0, N, K)
            expected = sorted(k for k in range(1, K + 1) if k % N in (g0, N - g0))
            if not (e == e0 and pos == pos0 and s in (1, -1)):
                ok_rep = False
            if 0 < g < N and not (s == 1 and pos == expected and e == Fr(N) * B(Fr(g, N)) / 2):
                ok_pos = False
            s1, e1, p1 = E_normal(g + N, N, K)
            s2, e2, p2 = E_normal(-g, N, K)
            if not ((s1, e1, p1) == (-s, e, pos) and (s2, e2, p2) == (-s, e, pos)):
                ok_sign_shift = False
        for g in range(1, (N - 1) // 2 + 1):
            s, e, pos = E_normal(g, N, K)
            if not (s == 1 and e == Fr(N) * B(Fr(g, N)) / 2):
                ok_fixed = False
        check("A1 N=%d: every representative g' of +-g gives E_g' = +-E_g (same exponent, same factors)" % N, ok_rep)
        check("A2 N=%d: for 0<g<N all factors are 1-q^n, n>=1, and E_g = q^{N B(g/N)/2}(1+...)" % N, ok_pos)
        check("A3 N=%d: E_{g+N} = E_{-g} = -E_g as normalized products" % N, ok_sign_shift)
        check("A4 N=%d: for 1<=g<=(N-1)/2 the leading coefficient is +1 and the exponent is N B(g/N)/2" % N, ok_fixed)
        # negative control: the exponent formula with the representative N+1 of the class of 1
        s, e, pos = E_normal(N + 1, N, K)
        control("A5 N=%d: naive exponent N B((N+1)/N)/2 equals the true exponent of E_{N+1}" % N,
                Fr(N) * B(Fr(N + 1, N)) / 2 == e)
        control("A6 N=%d: E_{N+1} = +E_1 (no sign change)" % N, s == 1)


# ---------------------------------------------------------------- B: Lemma 14.6 arithmetic

class LCG:
    def __init__(self, seed):
        self.x = seed

    def next(self, lo, hi):
        self.x = (6364136223846793005 * self.x + 1442695040888963407) % (1 << 64)
        return lo + (self.x >> 33) % (hi - lo + 1)


def partB():
    rng = LCG(20261118)
    for N in (5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41, 43, 47, 49, 121, 125, 169, 343):
        n = (N - 1) // 2
        G = list(range(1, n + 1))
        ident = all(Fr(N) * B(Fr(g, N)) / 2 == Fr(g * g, 2 * N) - Fr(g, 2) + Fr(N, 12) for g in G)
        check("B1 N=%d: N B(g/N)/2 = g^2/(2N) - g/2 + N/12 for every g" % N, ident)
        check("B2 N=%d: g^2 - N g is even for every g, so (S2 - N S1)/2 is an integer" % N,
              all((g * g - N * g) % 2 == 0 for g in G))
        h = (N + 1) // 2
        lin = all(frac(Fr(N) * B(Fr(g, N)) / 2 - Fr(h * g * g, N) - Fr(N, 12)) == 0 for g in G)
        check("B3 N=%d: exponent(e_g) = ((N+1)/2) g^2/N + N/12 mod 1 for every g" % N, lin)
        grid = True
        for s0 in range(12):
            for s2 in range(N):
                isint = frac(Fr(h * s2, N) + Fr(N * s0, 12)) == 0
                if isint != (s0 == 0 and s2 == 0):
                    grid = False
        check("B4 N=%d: ((N+1)/2) S2/N + N S0/12 in Z  <=>  12|S0 and N|S2 (all residues)" % N, grid)
        check("B5 N=%d: m -> (S0 mod 12, S2 mod N) is onto (e_1 -> (1,1), gcd(12,N)=1), index 12N" % N,
              gcd(12, N) == 1)
        rnd = True
        for _ in range(400 if N < 200 else 120):
            m = [rng.next(-30, 30) for _ in G]
            S0 = sum(m)
            S1 = sum(g * mg for g, mg in zip(G, m))
            S2 = sum(g * g * mg for g, mg in zip(G, m))
            b = sum((mg * Fr(N) * B(Fr(g, N)) / 2 for g, mg in zip(G, m)), Fr(0))
            Kq = (S2 - N * S1) // 2
            if (S2 - N * S1) % 2 != 0 or b != Fr(Kq, N) + Fr(N * S0, 12):
                rnd = False
            inLam = (S0 % 12 == 0) and (S2 % N == 0)
            if (b.denominator == 1) != inLam:
                rnd = False
        # vectors forced into the boundary cases
        for t in range(1, 12):
            m = [0] * n
            m[0] = t
            m[1 % n] += 0
            S0 = sum(m)
            S2 = sum(g * g * mg for g, mg in zip(G, m))
            b = sum((mg * Fr(N) * B(Fr(g, N)) / 2 for g, mg in zip(G, m)), Fr(0))
            if (b.denominator == 1) != ((S0 % 12 == 0) and (S2 % N == 0)):
                rnd = False
        check("B6 N=%d: random m: exponent = K/N + N S0/12 and (exponent in Z <=> m in Lambda_N)" % N, rnd)
        check("B7 N=%d: order of E_g at [0,1] is (1/2)B(0) = 1/12" % N, Fr(1, 2) * B(Fr(0)) == Fr(1, 12))
        # negative controls: weaker moduli in the criterion
        wrong6 = True
        for s0 in range(12):
            for s2 in range(N):
                isint = frac(Fr(h * s2, N) + Fr(N * s0, 12)) == 0
                if isint != (s0 % 6 == 0 and s2 == 0):
                    wrong6 = False
        control("B8 N=%d: exponent in Z <=> 6|S0 and N|S2" % N, wrong6)
        if N in (25, 49, 121, 125, 169, 343):
            p = min(q for q in range(2, N + 1) if N % q == 0)
            wrongp = True
            for s0 in range(12):
                for s2 in range(N):
                    isint = frac(Fr(h * s2, N) + Fr(N * s0, 12)) == 0
                    if isint != (s0 == 0 and s2 % p == 0):
                        wrongp = False
            control("B9 N=%d: exponent in Z <=> 12|S0 and p|S2" % N, wrongp)


# ---------------------------------------------------------------- C: cusps and orbits

class UF:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, a):
        while self.p[a] != a:
            self.p[a] = self.p[self.p[a]]
            a = self.p[a]
        return a

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.p[max(a, b)] = min(a, b)


def cusp_classes(N, with_sign=True):
    """classes of pairs (x,y) mod N, gcd(x,y,N)=1, under (x,y)~(x+y,y) [and (x,y)~(-x,-y)]"""
    nodes = [(x, y) for x in range(N) for y in range(N) if gcd(gcd(x, y), N) == 1]
    idx = {v: i for i, v in enumerate(nodes)}
    uf = UF(len(nodes))
    for (x, y) in nodes:
        i = idx[(x, y)]
        uf.union(i, idx[((x + y) % N, y)])
        if with_sign:
            uf.union(i, idx[((-x) % N, (-y) % N)])
    cls = {}
    for v in nodes:
        cls.setdefault(uf.find(idx[v]), []).append(v)
    rep = {}
    for r, members in cls.items():
        mn = min(members)
        for v in members:
            rep[v] = mn
    classes = sorted(set(rep.values()))
    return classes, rep


def galois_orbits(N, classes, rep, act):
    units = [t for t in range(1, N) if gcd(t, N) == 1] if N > 1 else [0]
    seen = {}
    orbits = []
    for c in classes:
        if c in seen:
            continue
        orb = set()
        for t in units:
            orb.add(rep[act(c, t, N)])
        orb = sorted(orb)
        for o in orb:
            seen[o] = len(orbits)
        orbits.append(orb)
    return orbits


def act_paper(c, t, N):
    x, y = c
    ti = pow(t, -1, N)
    return (x, (ti * y) % N)


def act_wrong(c, t, N):
    x, y = c
    ti = pow(t, -1, N)
    return ((ti * x) % N, y)


def well_defined(N, classes, rep, act):
    units = [t for t in range(1, N) if gcd(t, N) == 1]
    for v, r in rep.items():
        for t in units[:12]:
            if rep[act(v, t, N)] != rep[act(r, t, N)]:
                return False
    return True


def dehmz_scheme(N):
    """[DEHMZ, Lemma 2.8]: cusps = disjoint union over d|N of (mu_{N/d}^prim x (Z/d)^x)/[-1],
    G_Q acting on mu_{N/d} by zeta -> zeta^t. Points (a mod N/d, b mod d). Returns, per d,
    (number of points, number of rational points)."""
    out = {}
    units = [t for t in range(1, N) if gcd(t, N) == 1]
    for d in divisors(N):
        M = N // d
        pts = [(a % M if M > 1 else 0, b % d if d > 1 else 0)
               for a in range(max(M, 1)) if gcd(a, M) == 1
               for b in range(max(d, 1)) if gcd(b, d) == 1]
        pts = sorted(set(pts))

        def canon(pt):
            a, b = pt
            other = ((-a) % M if M > 1 else 0, (-b) % d if d > 1 else 0)
            return min(pt, other)
        cps = sorted(set(canon(pt) for pt in pts))
        rat = 0
        for c in cps:
            if all(canon(((c[0] * t) % M if M > 1 else 0, c[1])) == c for t in units):
                rat += 1
        out[d] = (len(cps), rat)
    return out


def partC():
    prime_powers = [(5, 5, 1), (7, 7, 1), (11, 11, 1), (13, 13, 1), (25, 5, 2), (49, 7, 2), (121, 11, 2),
                    (125, 5, 3), (169, 13, 2), (343, 7, 3)]
    for (N, p, a) in prime_powers:
        classes, rep = cusp_classes(N)
        ncusp = sum(phi(d) * phi(N // d) for d in divisors(N)) // 2
        check("C1 N=%d: number of cusps = (1/2) sum phi(d)phi(N/d) = %d" % (N, ncusp), len(classes) == ncusp)
        inv = {}
        good_inv = True
        for v, r in rep.items():
            x, y = v
            d = gcd(y, N)
            key = (d, x % d, y)
            keyneg = (d, (-x) % d, (-y) % N)
            k = min(key, keyneg)
            if k in inv and inv[k] != r:
                good_inv = False
            inv[k] = r
        check("C2 N=%d: +-(x mod gcd(y,N), y mod N) is a complete invariant of the cusp" % N,
              good_inv and len(set(inv.values())) == len(classes) and len(inv) == len(classes))
        check("C3 N=%d: g_t:[x,y]->[x,y/t] is well defined on cusps" % N, well_defined(N, classes, rep, act_paper))
        orbits = galois_orbits(N, classes, rep, act_paper)
        byd = {}
        for orb in orbits:
            d = gcd(orb[0][1], N)
            if any(gcd(c[1], N) != d for c in orb):
                byd = None
                break
            byd.setdefault(d, []).append(len(orb))
        ok = byd is not None
        if ok:
            for d in divisors(N):
                sizes = sorted(byd.get(d, []))
                if d == 1:
                    exp = [phi(N) // 2]
                elif d == N:
                    exp = [1] * (phi(N) // 2)
                else:
                    exp = [phi(N // d)] * (phi(d) // 2)
                if sizes != exp:
                    ok = False
        check("C4 N=%d: orbits per d: one of size phi(N)/2 (d=1), phi(d)/2 of size phi(N/d) (1<d<N), "
              "phi(N)/2 fixed (d=N)" % N, ok)
        # the 'Indeed' sentence: for d>1, x mod d is constant on an orbit (up to the sign of the pair) and
        # y_1 -> class of (x, d y_1) is injective
        indeed = True
        for d in divisors(N):
            if d == 1:
                continue
            M = N // d
            for x in range(d):
                if gcd(x, d) != 1:
                    continue
                ys = [d * y1 % N for y1 in range(max(M, 1)) if gcd(y1, M) == 1] if M > 1 else [0]
                imgs = [rep[(x % N, y)] if (x % N, y) in rep else None for y in ys]
                # x is only defined mod d: pick the lift x itself (gcd(x,y,N)=1 holds since gcd(x,d)=1)
                if None in imgs or len(set(imgs)) != len(ys):
                    indeed = False
                if (-x) % d == x % d:
                    indeed = False
        check("C5 N=%d: for d>1 the sign identifies no two pairs with the same x (x != -x mod d)" % N, indeed)
        norb = len(orbits)
        check("C6 N=%d: number of G_Q-orbits = 1 + (N-1)/2 = %d  (14.3)" % (N, 1 + (N - 1) // 2),
              norb == 1 + (N - 1) // 2 and 1 + sum(phi(p ** i) // 2 for i in range(1, a)) + phi(N) // 2 == norb)
        rational = [o[0] for o in orbits if len(o) == 1]
        check("C7 N=%d: the rational cusps are exactly the [x,0] (above infinity of X_0(N))" % N,
              all(c[1] % N == 0 for c in rational) and len(rational) == phi(N) // 2)
        k = len([o for o in orbits if len(o) > 1])
        check("C8 N=%d: number of non-rational orbits k = 1 + (p^(a-1)-1)/2" % N, k == 1 + (p ** (a - 1) - 1) // 2)
        # negative controls
        if N <= 125:
            cl2, rep2 = cusp_classes(N, with_sign=False)
            control("C9 N=%d: cusp count without the identification by -1 equals the true count" % N,
                    len(cl2) == ncusp)
        orbw = galois_orbits(N, classes, rep, act_wrong)
        ratw = [o[0] for o in orbw if len(o) == 1]
        control("C10 N=%d: with g_t acting on the numerator, the rational cusps are exactly the [x,0]" % N,
                all(c[1] % N == 0 for c in ratw) and len(ratw) == phi(N) // 2)
    # N = 21 and N = 20 (Remarks 14.10(1) and the introduction), and other odd levels
    for N in (15, 20, 21, 33, 35, 39, 45, 49, 25, 121):
        classes, rep = cusp_classes(N)
        ncusp = sum(phi(d) * phi(N // d) for d in divisors(N)) // 2
        orbits = galois_orbits(N, classes, rep, act_paper)
        rational = [o[0] for o in orbits if len(o) == 1]
        dz = dehmz_scheme(N)
        same_total = sum(v[0] for v in dz.values()) == len(classes) == ncusp
        per_d_ours = {}
        for c in classes:
            d = gcd(c[1], N)
            per_d_ours.setdefault(d, [0, 0])
            per_d_ours[d][0] += 1
        for c in rational:
            per_d_ours[gcd(c[1], N)][1] += 1
        same_rat = all(tuple(per_d_ours.get(d, [0, 0])) == dz[d] for d in divisors(N))
        check("C11 N=%d: cusp counts and rational-cusp counts per d agree with [DEHMZ, Lemma 2.8]" % N,
              same_total and same_rat)
        only_inf = all(c[1] % N == 0 for c in rational)
        nrat = len(rational)
        if N == 21:
            check("C12 N=21: exactly 6 rational cusps, all above infinity", only_inf and nrat == 6)
        elif N == 20:
            extra = sorted(c for c in rational if c[1] % N != 0)
            check("C13 N=20: 6 rational cusps, of which [1,10] and [3,10] are not above infinity",
                  nrat == 6 and len(extra) == 2 and all(gcd(c[1], 20) == 10 for c in extra))
            control("C14 N=20: the cusps above infinity are the only rational cusps", only_inf)
        elif N in (25, 49, 121):
            check("C15 N=%d: the cusps above infinity are the only rational cusps" % N, only_inf)


# ---------------------------------------------------------------- D: N = 49

def series_mul_factor(s, k, P):
    """multiply truncated series s (list, length P+1) by (1 - q^k)"""
    out = s[:]
    for i in range(P, k - 1, -1):
        out[i] -= s[i - k]
    return out


def partD():
    N = 49
    G = list(range(1, 25))
    m = [1] * 24
    check("D1 m=(1,...,1): sum m = 24 = 0 mod 12", sum(m) % 12 == 0)
    check("D2 m=(1,...,1): sum g^2 = 4900 = 0 mod 49", sum(g * g for g in G) == 4900 and 4900 % 49 == 0)
    expo = sum((Fr(N) * B(Fr(g, N)) / 2 for g in G), Fr(0))
    check("D3 sum_{g=1}^{24} 49 B(g/49)/2 = -2", expo == -2)
    check("D4 eta(z)/eta(49z) has exponent (1-49)/24 = -2", Fr(1 - 49, 24) == -2)
    P = 700
    factors = []
    sign = 1
    e_tot = Fr(0)
    for g in G:
        s, e, pos = E_normal(g, N, P)
        sign *= s
        e_tot += e
        factors.extend(pos)
    factors.sort()
    check("D5 the factors of prod_{g<=24} E_g up to q^700 are 1-q^n, 49 does not divide n, each once",
          factors == [n for n in range(1, P + 1) if n % 49 != 0] and sign == 1 and e_tot == -2)
    lhs = [0] * (P + 1)
    lhs[0] = 1
    for k in factors:
        lhs = series_mul_factor(lhs, k, P)
    for n in range(1, P // 49 + 1):
        lhs = series_mul_factor(lhs, 49 * n, P)
    rhs = [0] * (P + 1)
    rhs[0] = 1
    for n in range(1, P + 1):
        rhs = series_mul_factor(rhs, n, P)
    check("D6 q^2 u_m * prod(1-q^{49n}) = prod(1-q^n) exactly up to q^700, i.e. u_m = eta(z)/eta(49z)",
          lhs == rhs)
    # negative controls for R1: replace the representative 1 by 50
    s50, e50, pos50 = E_normal(50, N, P)
    naive = Fr(N) * B(Fr(50, N)) / 2 + sum((Fr(N) * B(Fr(g, N)) / 2 for g in G[1:]), Fr(0))
    control("D7 with representative 50 instead of 1 the naive exponent formula still gives -2", naive == -2)
    control("D8 with representative 50 instead of 1 the product is +eta(z)/eta(49z)", s50 == 1)
    pert = rhs[:]
    pert[137] += 1
    control("D9 perturbed series equals u_m", lhs == pert)
    # (Lig) for eta(z)/eta(49z)
    r = {1: 1, 49: -1}
    lig = (sum(r.values()) == 0 and sum(dl * rd for dl, rd in r.items()) % 24 == 0
           and sum((N // dl) * rd for dl, rd in r.items()) % 24 == 0)
    prodd = Fr(1)
    for dl, rd in r.items():
        prodd *= Fr(dl) ** rd
    sq = False
    for a in range(1, 60):
        for b in range(1, 60):
            if Fr(a * a, b * b) == prodd:
                sq = True
    check("D10 eta(z)/eta(49z) satisfies (Lig)", lig and sq)

    def ordlig(d):
        return sum((Fr(N * gcd(d, dl) ** 2 * rd, 24 * gcd(d, N // d) * d * dl) for dl, rd in r.items()), Fr(0))
    check("D11 orders of eta(z)/eta(49z) at cusps 0, 1/7, infinity of X_0(49): 2, 0, -2",
          (ordlig(1), ordlig(7), ordlig(49)) == (2, 0, -2))
    control("D12 eta(z)/eta(7z) has order 0 at the cusps 1/7 of X_0(49)",
            sum((Fr(N * gcd(7, dl) ** 2 * rd, 24 * gcd(7, N // 7) * 7 * dl) for dl, rd in {1: 1, 7: -1}.items()),
                Fr(0)) == 0)
    # genus of X_0(49)
    mu = Fr(49) * (1 + Fr(1, 7))
    nu2 = 0  # (-4/7) = -1
    nu3 = 2  # (-3/7) = +1
    nuinf = sum(phi(gcd(d, 49 // d)) for d in divisors(49))
    genus = 1 + mu / 12 - Fr(nu2, 4) - Fr(nu3, 3) - Fr(nuinf, 2)
    check("D13 genus of X_0(49) is 1 (mu=56, nu2=0, nu3=2, cusps=8)",
          genus == 1 and mu == 56 and nuinf == 8 and (-4) % 7 != 0 and pow(-4 % 7, 3, 7) == 6
          and pow(-3 % 7, 3, 7) == 1)
    # degree, ramification, div(u_m)
    classes, rep = cusp_classes(N)
    deg = phi(N) // 2
    w0 = {d: N // gcd(d * d, N) for d in divisors(N)}
    n0 = {d: phi(gcd(d, N // d)) for d in divisors(N)}
    cnt = {}
    for c in classes:
        d = gcd(c[1], N)
        cnt[d] = cnt.get(d, 0) + 1
    ram = all(cnt[d] * (N // d) // w0[d] == deg * n0[d] and (cnt[d] * (N // d)) % w0[d] == 0 for d in divisors(N))
    check("D14 deg pi = 21, and sum of ramification indices over each cusp of X_0(49) is 21", deg == 21 and ram)
    check("D15 pi is unramified above 0 and infinity (e = 1), and e = 7 above the cusps 1/7",
          (N // 1) // w0[1] == 1 and (N // 49) // w0[49] == 1 and (N // 7) // w0[7] == 7)
    control("D16 pi is unramified above every cusp", (N // 7) // w0[7] == 1)
    divok = True
    for c in classes:
        x, y = c
        d = gcd(y, N)
        o = sum((Fr(d, 2) * B(frac(Fr(x * g, d))) for g in G), Fr(0))
        want = 2 if d == 1 else (-2 if d == 49 else 0)
        if o != want:
            divok = False
    check("D17 by (14.5), div(u_m) = 2(Z_0 - Z_inf): order 2 at the 21 cusps over 0, -2 at the 21 rational, 0 else",
          divok and cnt[1] == 21 and cnt[49] == 21)
    orbits = galois_orbits(N, classes, rep, act_paper)
    rational = [o[0] for o in orbits if len(o) == 1]
    z0 = [o for o in orbits if gcd(o[0][1], N) == 1]
    check("D18 Z_0 is one G_Q-orbit of 21 cusps; every rational cusp lies above infinity (pi_* kills C^inf(49))",
          len(z0) == 1 and len(z0[0]) == 21 and all(c[1] % N == 0 for c in rational) and len(rational) == 21)
    check("D19 pi_*(Z_0 - Z_inf) = 21((0)-(inf)) with 21 odd", cnt[1] * 1 == 21 and cnt[49] == 21 and 21 % 2 == 1)


# ---------------------------------------------------------------- E: table arithmetic

def partE():
    c_inf49 = 7 * 26183855453442042671
    check("E1 |C^inf(49)| = 7*26183855453442042671 = 7^3*113*2437*1940454849859",
          c_inf49 == 7 ** 3 * 113 * 2437 * 1940454849859)
    check("E2 |C^inf(49)| is odd", c_inf49 % 2 == 1)
    check("E3 52367710906884085342 = 2*26183855453442042671 (index 2 at 49)",
          52367710906884085342 == 2 * 26183855453442042671)
    check("E4 227555 = 5*71*641 (N=25)", 227555 == 5 * 71 * 641)
    check("E5 182 = 2*7*13 and 364 = 2*182 (N=21: index 2)", 182 == 2 * 7 * 13 and 364 == 2 * 182)
    check("E6 20 = 2^2*5 and 60 = 3*20 (N=20)", 20 == 2 ** 2 * 5 and 60 == 3 * 20)
    control("E7 52367710906884085342 = 2*26183855453442042671 + 1", 52367710906884085342 == 2 * 26183855453442042671 + 1)
    control("E8 C^inf(21) and J_1(21)(Q)_tors have the same order", 182 == 364)


# ---------------------------------------------------------------- F: Section 13, sign of u_m

def primes_upto(n):
    return [q for q in range(5, n + 1) if all(q % r for r in range(2, int(q ** 0.5) + 1))]


def partF():
    allok_unit, allok_ord, allok_lat, ok134, ok135 = True, True, True, True, True
    for p in primes_upto(113):
        K = 6 * p
        for k in range(1, (p - 1) // 2 + 1):
            s0, e0, pos0 = E_normal(k, p, K)
            for kk in range(-3 * p, 3 * p + 1):
                if kk % p == 0 or rep0(kk, p) != k:
                    continue
                s, e, pos = E_normal(kk, p, K)
                if not (pos == pos0 and e == e0 and s in (1, -1)):
                    allok_unit = False
                if (kk * kk - k * k) % p != 0:
                    allok_lat = False
                for a in range(1, p):
                    if B(frac(Fr(a * kk, p))) != B(frac(Fr(a * k, p))):
                        allok_ord = False
        if Fr(p) * (8 * B(Fr(1, p)) - 2 * B(Fr(2, p))) / 2 != Fr(p - 4, 2):
            ok134 = False
        y = (-4 * pow(3, -1, p)) % p
        for yy in (y, y - p, y + p):
            x = 4 - yy
            bmu = Fr(p) * (x * B(Fr(1, p)) + yy * B(Fr(2, p))) / 2
            if frac(bmu - Fr(p, 3)) != 0:
                ok135 = False
    check("F1 p<=113: for every representative k' of +-k, E_k' = +-E_k with the same factors and exponent "
          "(unit part, pattern, character at T independent of the sign)", allok_unit)
    check("F2 p<=113: orders p B({a k'/p})/2 at the cusps P_a do not depend on the representative", allok_ord)
    check("F3 p<=113: k'^2 = k^2 mod p, so the lattice Lambda does not depend on the representatives", allok_lat)
    check("F4 p<=113: v = E_1^8 E_2^-2 has exponent (p-4)/2 (Lemma 13.4)", ok134)
    check("F5 p<=113: b_mu = p/3 mod 1 for mu = x e_1 + y e_2, x+y=4, 3y=-4 mod p (Lemma 13.5)", ok135)
    control("F6 p=7: E_{8} = +E_1", E_normal(8, 7, 42)[0] == 1)


# ---------------------------------------------------------------- G: Lemma 14.5 indices

def partG():
    ok = True
    for (p, a) in ((5, 2), (5, 3), (7, 2), (7, 3), (11, 2), (13, 2), (5, 4)):
        N = p ** a
        g0 = p ** (a - 1)
        if not (1 <= g0 <= (N - 1) // 2 and 2 <= (N - 1) // 2 and rep0(1, N) != rep0(2, N)
                and gcd(3, N) == 1):
            ok = False
    check("G1 a>=2: 1, 2 and g_0 = p^(a-1) are distinct indices in 1..(N-1)/2; 3 is a unit mod N", ok)


def main():
    partA()
    partB()
    partC()
    partD()
    partE()
    partF()
    partG()
    bad = 0
    for name, ok in POS:
        print("[%s] %s" % ("ok  " if ok else "FAIL", name))
        if not ok:
            bad += 1
    for name, val in NEG:
        print("[%s] negative control rejected: %s" % ("ok  " if not val else "FAIL", name))
        if val:
            bad += 1
    if bad == 0 and len(POS) > 0 and len(NEG) > 0:
        print("RESULT: PASS (%d checks, %d negative controls)" % (len(POS), len(NEG)))
        return 0
    print("RESULT: FAIL (%d failures)" % bad)
    return 1


if __name__ == "__main__":
    try:
        code = main()
    except Exception as exc:  # fail closed
        print("RESULT: FAIL (exception %s: %s)" % (type(exc).__name__, exc))
        code = 1
    sys.exit(code)
