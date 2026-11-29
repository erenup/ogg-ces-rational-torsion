#!/usr/bin/env python3
"""Exact checks of the finite facts used in proofs/THREE_BRANCH_D.md (Theorem D, p = 3, 9 | N).

Python standard library only; exact arithmetic; no assert; fails closed; deterministic; identical output
under "python3 -I" and "python3 -I -O".

 T1  Lemma 2.1: for gamma in Gamma' = Gamma_0(L/3) ∩ Gamma^0(3) and 0 <= j < r (r^2 | L), with j' = j d/a mod r,
     the matrix gamma_j = tau_{3j} gamma tau_{3j'}^{-1} is integral, lies in Gamma', has lower right entry
     = d modulo every prime l | L, l != 3, is congruent to T^{3j/r} gamma T^{-3j'/r} modulo 81, and
     sum_j phi(gamma_j) = r phi(gamma) mod 3 for phi = phi_b, phi_c, phi_d.
     Controls: j' = j gives non-integral matrices; r || L gives non-integral matrices.
 T2  (R2)-(R4), computed on finite quotients.
     (i) Modulo 27 (cases a = 1, 2) and modulo 81 (a = 1, 2, 3): the image G of Gamma' has the expected order;
     phi_b, phi_c, phi_d are homomorphisms G -> Z/3; the number of homomorphisms G -> Z/3 is computed (all
     value vectors on a generating set that are compatible with the Cayley graph of G) and equals 27, so
     Hom(G, Z/3) = V = <phi_b, phi_c, phi_d>.
     (ii) Modulo 27: the matrices of T and iota on V; N_0 phi_b != 0, N_0 phi_c = 0; the solutions in V of
     c∘iota = T^{-1}.c are exactly the multiples of N_0 phi_b.
     (iii) With a Dirichlet component, computed and not put in by hand: modulo 189 = 27 * 7, for L' = 3^a * 49
     (a = 1, 2), the image G of Gamma' has 81 homomorphisms to Z/3, spanned by phi_b, phi_c, phi_d and
     chi(d mod 7) (chi a cubic character modulo 7); T and iota fix chi; and among these 81 homomorphisms the
     solutions of c∘iota = T^{-1}.c are exactly <N_0 phi_b> ⊕ <chi> (9 elements).
     Controls: phi_b does not satisfy the relation (modulo 27 and modulo 189); phi_b + chi does not.
     Not covered: (R2) for general moduli m (this is [THREE_PRIMARY_SOURCE, Lemma 2.1(b)] and the argument in the proof file).
 T3  (R7): characters on Gamma' from the eta multiplier (Dedekind sums): kappa(z/3) = eta(z/3)/eta(3z) has
     character ±phi_b + e phi_c; f_b(z/3) = (eta(z/3)/eta(z))^4 has ±phi_b; f_c(z/3) has ±phi_c (v = 2, 3).
     Controls (the same tests applied to wrong data must reject): f_b(z) in place of f_b(z/3) does not have
     character ±phi_b; (eta(z/3)/eta(z))^2 (wrong exponent) does not have a character of order 3; exactly one
     of the functions kappa(z/3) f_b(z/3)^{±1} has a character that is a multiple of phi_c, and the test used
     for kappa(z/3) rejects it.
 T4  t_9, u_b, u_c: Ligozat's conditions, orders at infinity (-1, -1, -3^{v-1}), patterns 0.
 T5  Consequence test, for the levels N <= NMAX divisible by 9 and by a prime = 1 mod 3.  The checker computes
     the invariants of the plus Eisenstein kernel E+(N) (module eisplus_elliptic.py) and of C(N)[3^infty]
     (eta quotients, module lib/check_cuspidal.py; this is C(N) itself because every rational modular unit is
     an eta quotient with integral exponents satisfying Ligozat's four conditions: proofs/THREE_BRANCH_D.md, Remark
     5.1, and Lemma 1.1 of proofs/MAIN_PROOF.md).  By theory C(N)[3^infty] ⊆ J_0(N)(Q)[3^infty] ⊆ E+(N).
     The checker does not verify this embedding (the two groups are computed in different ambient groups); it
     verifies the inequality of orders ord_3 #C(N) <= ord_3 #E+(N) and fails if it is violated.  Where the
     orders agree the three groups are equal, so the 3-part of the conjecture is proved for this N by the
     computation ("CONFIRMED"; the invariants are then also required to agree); otherwise nothing is concluded.
     Validation: N = 27 gives [1]; control: T_l - l gives the trivial group at N = 27.
Usage: python3 -I -O check_p3D.py [NMAX]   (default 600)
"""
import sys, os, importlib.util
from fractions import Fraction
from math import gcd
from typing import NoReturn


def fail(msg) -> NoReturn:
    print("FAIL:", msg)
    print("RESULT: FAIL")
    sys.exit(1)


def ok(name, msg):
    print("%-3s ok: %s" % (name, msg))


def factor(n):
    f = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def phis(g, a3):
    """(phi_b, phi_c, phi_d) of g = (a, b, c, d) in Gamma' (3 | b, 3^a3 | c), values in Z/3"""
    a, b, c, d = g
    pb = ((b // 3) * pow(d, -1, 3)) % 3
    pc = ((c // 3 ** a3) * pow(a, -1, 3)) % 3
    e = 1 if d % 3 == 1 else -1
    pd = ((e * d - 1) // 3) % 3
    return (pb, pc, pd)


def gamma_prime_samples(Lp, bound):
    """elements (a, b, c, d) of Gamma_0(Lp) ∩ Gamma^0(3), Lp = L/3"""
    out = []
    for k in range(-bound, bound + 1):
        c = Lp * k
        for d in range(-bound, bound + 1):
            if gcd(c, d) != 1 or d % 3 == 0:
                continue
            if c == 0:
                if abs(d) != 1:
                    continue
                for t in (-6, -3, 0, 3, 6):
                    out.append((d, t, 0, d))
                continue
            # a d - b c = 1 with 3 | b:  a = d^{-1} mod |3c|
            a = pow(d, -1, 3 * abs(c))
            b = (a * d - 1) // c
            if (a * d - 1) % c or b % 3:
                fail("sample construction")
            out.append((a, b, c, d))
    return out


def part_T1():
    tot = 0
    for L, r in ((9 * 49, 7), (27 * 49, 7), (9 * 49 * 13, 7), (9 * 169 * 7, 13), (9 * 25 * 7, 5), (81 * 49, 7)):
        Lp = L // 3
        a3 = 0
        while (Lp // 3 ** a3) % 3 == 0:
            a3 += 1
        primes = [l for l in factor(L) if l != 3]
        rinv81 = pow(r, -1, 81)
        for g in gamma_prime_samples(Lp, 4):
            a, b, c, d = g
            if c % (r * r):
                fail("T1: r^2 does not divide c")
            u = (d * pow(a, -1, r)) % r
            sums = [0, 0, 0]
            seen = set()
            for j in range(r):
                j2 = (j * u) % r
                seen.add(j2)
                e11 = Fraction(a) + Fraction(3 * j * c, r)
                e12 = Fraction(b) + Fraction(3 * (j * d - j2 * a), r) - Fraction(9 * j * j2 * c, r * r)
                e22 = Fraction(d) - Fraction(3 * j2 * c, r)
                if any(x.denominator != 1 for x in (e11, e12, e22)):
                    fail("T1: gamma_j not integral")
                gj = (int(e11), int(e12), c, int(e22))
                if gj[0] * gj[3] - gj[1] * gj[2] != 1 or gj[1] % 3 or gj[2] % Lp:
                    fail("T1: gamma_j not in Gamma'")
                for l in primes:
                    if (gj[3] - d) % l:
                        fail("T1: lower right entry changes modulo %d" % l)
                # 3-adic comparison modulo 81: T^{x} gamma T^{-y}, x = 3 j / r, y = 3 j' / r
                x, y = (3 * j * rinv81) % 81, (3 * j2 * rinv81) % 81
                m11 = (a + x * c) % 81
                m12 = (b + x * d - y * (a + x * c)) % 81
                m22 = (d - y * c) % 81
                if (gj[0] % 81, gj[1] % 81, gj[3] % 81) != (m11, m12, m22):
                    fail("T1: 3-adic identity")
                pj = phis(gj, a3)
                for t in range(3):
                    sums[t] += pj[t]
            if len(seen) != r:
                fail("T1: j -> j' is not a bijection")
            pg = phis(g, a3)
            for t in range(3):
                if (sums[t] - r * pg[t]) % 3:
                    fail("T1: sum_j phi(gamma_j) != r phi(gamma)")
            tot += 1
    # controls
    a, b, c, d = gamma_prime_samples(147, 3)[5]
    bad = False
    for j in range(1, 7):
        e12 = Fraction(b) + Fraction(3 * (j * d - j * a), 7) - Fraction(9 * j * j * c, 49)
        if e12.denominator != 1:
            bad = True
    u_is_one = (d * pow(a, -1, 7)) % 7 == 1
    if not bad and not u_is_one:
        fail("T1 control: j' = j should give a non-integral matrix")
    hit = False
    for g in gamma_prime_samples(21, 3):          # L = 63, r = 7 only to the first power
        a, b, c, d = g
        if c % 49 == 0:
            continue
        u = (d * pow(a, -1, 7)) % 7
        for j in range(1, 7):
            j2 = (j * u) % 7
            e12 = Fraction(b) + Fraction(3 * (j * d - j2 * a), 7) - Fraction(9 * j * j2 * c, 49)
            e11 = Fraction(a) + Fraction(3 * j * c, 7)
            if e12.denominator != 1 or e11.denominator != 1:
                hit = True
    if not hit:
        fail("T1 control: r || L should give non-integral matrices")
    ok("T1", "Lemma 2.1: %d elements gamma of Gamma' at 6 pairs (L, r); both controls passed" % tot)


# ---------------------------------------------------------------- T2
def mmul(x, y, m):
    return ((x[0] * y[0] + x[1] * y[2]) % m, (x[0] * y[1] + x[1] * y[3]) % m,
            (x[2] * y[0] + x[3] * y[2]) % m, (x[2] * y[1] + x[3] * y[3]) % m)


def minv(x, m):
    return (x[3] % m, (-x[1]) % m, (-x[2]) % m, x[0] % m)


def closure(gens, m) -> set:
    one = (1, 0, 0, 1)
    seen: set = {one}
    stack: list = [one]
    while stack:
        x = stack.pop()
        for g in gens:
            y = mmul(x, g, m)
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def sym(x, m):
    """representative with entries in (-m/2, m/2] to evaluate phi_d, phi_b, phi_c"""
    return tuple(v if v <= m // 2 else v - m for v in x)


def hom_space(gens, m):
    """G = the subgroup of SL_2(Z/m) generated by gens.  Returns (w, W): w maps every element x of G to the
    exponent vector modulo 3 of a word in the generators representing x (spanning tree of the Cayley graph);
    W is the list of all f in F_3^k (k = len(gens)) for which x -> f . w(x) is a homomorphism G -> Z/3 with
    value f[i] at gens[i].  A vector f qualifies if and only if f . (w(x) + e_i - w(x g_i)) = 0 for all x in G
    and all i (then the function x -> f . w(x) satisfies phi(x g_i) = phi(x) + f_i, and every element of the
    finite group G is a product of generators).  So len(W) is the number of homomorphisms G -> Z/3."""
    k = len(gens)
    one = (1, 0, 0, 1)
    w = {one: (0,) * k}
    queue = [one]
    cons = set()
    head = 0
    while head < len(queue):
        x = queue[head]
        head += 1
        wx = w[x]
        for i, g in enumerate(gens):
            y = mmul(x, g, m)
            v = tuple((wx[t] + (1 if t == i else 0)) % 3 for t in range(k))
            wy = w.get(y)
            if wy is None:
                w[y] = v
                queue.append(y)
            else:
                c = tuple((v[t] - wy[t]) % 3 for t in range(k))
                if any(c):
                    cons.add(c)
    W = []
    for idx in range(3 ** k):
        f = tuple((idx // 3 ** t) % 3 for t in range(k))
        if all(sum(f[t] * c[t] for t in range(k)) % 3 == 0 for c in cons):
            W.append(f)
    return w, W


def dot3(f, v):
    return sum(x * y for x, y in zip(f, v)) % 3


def span3(vectors, k):
    """the F_3-span of the given vectors of length k, as a set"""
    out = {(0,) * k}
    for v in vectors:
        out = {tuple((u[t] + c * v[t]) % 3 for t in range(k)) for u in out for c in range(3)}
    return out


def part_T2():
    # (i), (ii): modulo 27
    for a3 in (1, 2):
        m = 27
        gens = [(1, 3, 0, 1), (1, 0, 3 ** a3, 1), (4, 0, 0, 7), (26, 0, 0, 26)]
        G = closure(gens, m)
        want = 17496 // (3 * 4) if a3 == 1 else 17496 // (3 * 12)
        direct = sum(1 for a in range(m) for b in range(0, m, 3) for c in range(0, m, 3 ** a3) for d in range(m)
                     if (a * d - b * c) % m == 1)
        if len(G) != direct or direct != want:
            fail("T2: order of the image of Gamma' mod 27 (a=%d): %d %d %d" % (a3, len(G), direct, want))
        lst = sorted(G)
        ph: dict = {x: phis(sym(x, m), a3) for x in lst}
        # homomorphism property on generators against all elements (enough: gens generate)
        for x in lst:
            for g in gens:
                z = mmul(x, g, m)
                for t in range(3):
                    if (ph[z][t] - ph[x][t] - ph[g][t]) % 3:
                        fail("T2: phi_%d is not a homomorphism (a=%d)" % (t, a3))
        vals = [ph[(1, 3, 0, 1)], ph[(1, 0, 3 ** a3, 1)], ph[(4, 0, 0, 7)]]
        if vals != [(1, 0, 0), (0, 1, 0), (0, 0, 2)]:
            fail("T2: values on generators %s" % (vals,))
        # number of homomorphisms G -> Z/3, computed
        w, W = hom_space(gens, m)
        if set(w) != G:
            fail("T2: Cayley graph does not cover the group (a=%d)" % a3)
        if len(W) != 27:
            fail("T2: the image of Gamma' mod 27 has %d homomorphisms to Z/3, expected 27 (a=%d)" % (len(W), a3))
        if span3([tuple(ph[g][t] for g in gens) for t in range(3)], len(gens)) != set(W):
            fail("T2: Hom(G, Z/3) is not spanned by phi_b, phi_c, phi_d (a=%d)" % a3)
        # T-action: (T.phi)(g) = phi(T^{-1} g T) expressed in the basis via values on the generators
        T, Ti = (1, 1, 0, 1), (1, 26, 0, 1)

        def coords(fun):
            v = [fun((1, 3, 0, 1)), fun((1, 0, 3 ** a3, 1)), fun((4, 0, 0, 7))]
            return (v[0] % 3, v[1] % 3, (v[2] * 2) % 3)          # phi_d((4,0;0,7)) = 2

        Tmat, Imat = [], []
        for t in range(3):
            ct = coords(lambda g, t=t: ph[mmul(mmul(Ti, g, m), T, m)][t])
            # verify the expression on all elements
            for x in lst:
                y = mmul(mmul(Ti, x, m), T, m)
                if (ph[y][t] - sum(ct[s] * ph[x][s] for s in range(3))) % 3:
                    fail("T2: T-action is not linear on V (a=%d)" % a3)
            Tmat.append(ct)
            ci = coords(lambda g, t=t: ph[(g[0], (-g[1]) % m, (-g[2]) % m, g[3])][t])
            for x in lst:
                y = (x[0], (-x[1]) % m, (-x[2]) % m, x[3])
                if (ph[y][t] - sum(ci[s] * ph[x][s] for s in range(3))) % 3:
                    fail("T2: iota-action is not linear on V (a=%d)" % a3)
            Imat.append(ci)
        # T^{-1}.phi = phi(T g T^{-1})
        Timat = []
        for t in range(3):
            ct = coords(lambda g, t=t: ph[mmul(mmul(T, g, m), Ti, m)][t])
            Timat.append(ct)
        N0b = tuple((Tmat[0][s] - (1 if s == 0 else 0)) % 3 for s in range(3))
        N0c = tuple((Tmat[1][s] - (1 if s == 1 else 0)) % 3 for s in range(3))
        if N0b == (0, 0, 0) or N0c != (0, 0, 0):
            fail("T2: N_0 phi_b = %s, N_0 phi_c = %s" % (N0b, N0c))
        sols = []
        for x in range(3):
            for y in range(3):
                for wc in range(3):
                    v = (x, y, wc)
                    lhs = tuple(sum(v[t] * Imat[t][s] for t in range(3)) % 3 for s in range(3))
                    rhs = tuple(sum(v[t] * Timat[t][s] for t in range(3)) % 3 for s in range(3))
                    if lhs == rhs:
                        sols.append(v)
        expect = sorted(tuple((k * N0b[s]) % 3 for s in range(3)) for k in range(3))
        if sorted(sols) != expect:
            fail("T2: solutions of c∘iota = T^{-1}.c in V (a=%d): %s" % (a3, sorted(sols)))
        if (1, 0, 0) in sols:
            fail("T2 control: phi_b should not satisfy the relation")
    # (i): modulo 81
    for a3 in (1, 2, 3):
        m = 81
        gens = [(1, 3, 0, 1), (1, 0, 3 ** a3, 1), (2, 0, 0, 41), (80, 0, 0, 80)]
        w, W = hom_space(gens, m)
        # the image of Gamma' modulo 81: a a unit, 3 | b, 3^a3 | c, d = (1 + b c)/a
        want = 54 * 27 * (81 // 3 ** a3)
        if len(w) != want:
            fail("T2: order of the image of Gamma' mod 81 (a=%d): %d, expected %d" % (a3, len(w), want))
        for x in w:
            if x[1] % 3 or x[2] % 3 ** a3 or (x[0] * x[3] - x[1] * x[2]) % m != 1:
                fail("T2: generated element outside the image of Gamma' mod 81")
        if len(W) != 27:
            fail("T2: the image of Gamma' mod 81 has %d homomorphisms to Z/3, expected 27 (a=%d)" % (len(W), a3))
        fvec = [tuple(phis(sym(g, m), a3)[t] for g in gens) for t in range(3)]
        if span3(fvec, len(gens)) != set(W):
            fail("T2: Hom(G mod 81, Z/3) is not spanned by phi_b, phi_c, phi_d (a=%d)" % a3)
        for x, wx in w.items():
            px = phis(sym(x, m), a3)
            for t in range(3):
                if (px[t] - dot3(fvec[t], wx)) % 3:
                    fail("T2: phi_%d is not a homomorphism modulo 81 (a=%d)" % (t, a3))
    # (iii): modulo 189 = 27 * 7, L' = 3^a3 * 49, with the cubic character modulo 7
    dlog7 = {1: 0, 3: 1, 2: 2, 6: 3, 4: 4, 5: 5}                 # 3^k mod 7 -> k
    if any(pow(3, k, 7) != x for x, k in dlog7.items()):
        fail("T2: discrete logarithm table modulo 7")

    def crt(x27, x7):
        return tuple((28 * u + 162 * v) % 189 for u, v in zip(x27, x7))

    for a3 in (1, 2):
        m = 189
        one = (1, 0, 0, 1)
        gens = [crt(h, one) for h in ((1, 3, 0, 1), (1, 0, 3 ** a3, 1), (4, 0, 0, 7), (26, 0, 0, 26))]
        gens += [crt(one, (1, 1, 0, 1)), crt(one, (3, 0, 0, 5))]
        w, W = hom_space(gens, m)
        want = (17496 // (3 * 4) if a3 == 1 else 17496 // (3 * 12)) * 42
        if len(w) != want:
            fail("T2: order of the image of Gamma' mod 189 (a=%d): %d, expected %d" % (a3, len(w), want))
        for x in w:
            if x[1] % 3 or x[2] % 3 ** a3 or x[2] % 7 or (x[0] * x[3] - x[1] * x[2]) % m != 1:
                fail("T2: generated element outside the image of Gamma' mod 189")
        if len(W) != 81:
            fail("T2: the image of Gamma' mod 189 has %d homomorphisms to Z/3, expected 81 (a=%d)" % (len(W), a3))

        def four(x):
            pb, pc, pd = phis(sym(tuple(v % 27 for v in x), 27), a3)
            return (pb, pc, pd, dlog7[x[3] % 7] % 3)

        k = len(gens)
        fvec = [tuple(four(g)[t] for g in gens) for t in range(4)]       # phi_b, phi_c, phi_d, chi
        if span3(fvec, k) != set(W):
            fail("T2: Hom(G mod 189, Z/3) is not spanned by phi_b, phi_c, phi_d, chi (a=%d)" % a3)
        for x, wx in w.items():
            fx = four(x)
            for t in range(4):
                if (fx[t] - dot3(fvec[t], wx)) % 3:
                    fail("T2: basis function %d is not a homomorphism modulo 189 (a=%d)" % (t, a3))
        T, Ti = (1, 1, 0, 1), (1, 188, 0, 1)
        conjT = [w[mmul(mmul(Ti, g, m), T, m)] for g in gens]        # word vectors of T^{-1} g T
        conjTi = [w[mmul(mmul(T, g, m), Ti, m)] for g in gens]       # word vectors of T g T^{-1}
        iot = [w[(g[0], (-g[1]) % m, (-g[2]) % m, g[3])] for g in gens]

        def act(f, words):
            return tuple(dot3(f, wv) for wv in words)

        N0b = tuple((u - v) % 3 for u, v in zip(act(fvec[0], conjT), fvec[0]))
        N0c = tuple((u - v) % 3 for u, v in zip(act(fvec[1], conjT), fvec[1]))
        if not any(N0b) or any(N0c):
            fail("T2: N_0 phi_b, N_0 phi_c modulo 189 (a=%d)" % a3)
        if act(fvec[3], conjT) != fvec[3] or act(fvec[3], iot) != fvec[3]:
            fail("T2: T or iota does not fix the Dirichlet character (a=%d)" % a3)
        sols = {f for f in W if act(f, iot) == act(f, conjTi)}
        expect = {tuple((c1 * N0b[t] + c2 * fvec[3][t]) % 3 for t in range(k)) for c1 in range(3) for c2 in range(3)}
        if len(expect) != 9 or sols != expect:
            fail("T2: solutions of c∘iota = T^{-1}.c modulo 189 (a=%d): %d solutions" % (a3, len(sols)))
        if fvec[0] in sols or tuple((u + v) % 3 for u, v in zip(fvec[0], fvec[3])) in sols:
            fail("T2 control: phi_b and phi_b + chi should not satisfy the relation")
    ok("T2", "Hom(G, Z/3) computed: 27 = <phi_b, phi_c, phi_d> modulo 27 (a = 1, 2) and modulo 81 (a = 1, 2, 3), "
             "81 = V ⊕ <chi_7> modulo 189 (a = 1, 2); N_0 phi_b != 0 = N_0 phi_c; T and iota fix chi_7; the "
             "relation c∘iota = T^-1.c cuts out <N_0 phi_b> in V and <N_0 phi_b> ⊕ <chi_7> modulo 189; controls passed")


# ---------------------------------------------------------------- T3: eta multipliers
def dedekind(h, k):
    s = Fraction(0)
    for r in range(1, k):
        x = Fraction(h * r, k)
        s += Fraction(r, k) * (x - (x.numerator // x.denominator) - Fraction(1, 2))
    return s


def eta_log(a, b, c, d):
    """E with eta(gamma z) = exp(pi i E) (-i(cz+d))^{1/2} eta(z), for c > 0"""
    return Fraction(a + d, 12 * c) + dedekind(-d, c)


def frac1(x):
    return x - (x.numerator // x.denominator)


def char_fit(samples, a3, valfun):
    """The character gamma -> exp(2 pi i valfun(gamma)) on the samples of Gamma', in the basis phi_b, phi_c,
    phi_d.  Returns ("order", None) if some value is not in (1/3)Z/Z, ("fit", None) if the values are not
    given by exactly one element of V, and ("ok", (x, y, w)) otherwise."""
    fit = None
    for g in samples:
        val = valfun(g)
        if (3 * val).denominator != 1:
            return "order", None
        pb, pc, pd = phis(g, a3)
        cand = {(x, y, w) for x in range(3) for y in range(3) for w in range(3)
                if frac1(Fraction(x * pb + y * pc + w * pd, 3)) == val}
        fit = cand if fit is None else (fit & cand)
    if fit is None or len(fit) != 1:
        return "fit", None
    return "ok", next(iter(fit))


def is_kappa_type(x):
    """±phi_b + e phi_c"""
    return x is not None and x[0] != 0 and x[2] == 0


def is_pm(x, t):
    """± the t-th basis element"""
    return x is not None and x[t] != 0 and all(x[s] == 0 for s in range(3) if s != t)


def part_T3():
    for a3, Lp in ((1, 3), (1, 21), (2, 9), (2, 63)):
        samples = [g for g in gamma_prime_samples(Lp, 9) if g[2] > 0]
        E = {}
        for g in samples:
            a, b, c, d = g
            # functions of z/3:  eta(z/3) -> matrix (a, b/3; 3c, d);  eta(z) -> (a b; c d);  eta(3z) -> (a, 3b; c/3, d)
            E[g] = (eta_log(a, b // 3, 3 * c, d), eta_log(a, b, c, d), eta_log(a, 3 * b, c // 3, d),
                    eta_log(a, 9 * b, c // 9, d) if a3 == 2 else None)

        def v_kappa(g):                                    # kappa(z/3) = eta(z/3)/eta(3z)
            return frac1((E[g][0] - E[g][2]) / 2)

        def v_fb(g):                                       # f_b(z/3) = (eta(z/3)/eta(z))^4
            return frac1(4 * (E[g][0] - E[g][1]) / 2)

        def v_fc(g):
            if a3 == 1:                                    # v = 2: f_c(z/3) = f_b(z) = (eta(z)/eta(3z))^4
                return frac1(4 * (E[g][1] - E[g][2]) / 2)
            return frac1(4 * (E[g][2] - E[g][3]) / 2)      # v = 3: f_c(z/3) = f_b(3z)

        res = {}
        for name, fun in (("kappa", v_kappa), ("fb", v_fb), ("fc", v_fc)):
            status, x = char_fit(samples, a3, fun)
            if status == "order":
                fail("T3: %s(z/3) does not have a character of order 3 on Gamma' (Lp=%d)" % (name, Lp))
            if status != "ok":
                fail("T3: character of %s(z/3) not determined (Lp=%d)" % (name, Lp))
            res[name] = x
        xk, xb, xc = res["kappa"], res["fb"], res["fc"]
        if not is_kappa_type(xk):
            fail("T3: kappa(z/3) should have character ±phi_b + e phi_c, got %s" % (xk,))
        if not is_pm(xb, 0):
            fail("T3: f_b(z/3) should have character ±phi_b, got %s" % (xb,))
        if not is_pm(xc, 1):
            fail("T3: f_c(z/3) should have character ±phi_c, got %s" % (xc,))
        # controls: the same tests must reject wrong data
        status, x = char_fit(samples, a3, lambda g: frac1(4 * (E[g][1] - E[g][2]) / 2))      # f_b(z)
        if status != "ok" or is_pm(x, 0):
            fail("T3 control 1: f_b(z) in place of f_b(z/3) was not rejected (Lp=%d): %s %s" % (Lp, status, x))
        c1 = x
        status, x = char_fit(samples, a3, lambda g: frac1(2 * (E[g][0] - E[g][1]) / 2))      # (eta(z/3)/eta(z))^2
        if status != "order":
            fail("T3 control 2: the exponent 2 in place of 4 was not rejected (Lp=%d): %s %s" % (Lp, status, x))
        rejected = []
        for sg in (1, -1):                                                                   # kappa(z/3) f_b(z/3)^sg
            status, x = char_fit(samples, a3, lambda g, sg=sg: frac1(v_kappa(g) + sg * v_fb(g)))
            if status != "ok":
                fail("T3 control 3: character of kappa(z/3) f_b(z/3)^%d not determined (Lp=%d)" % (sg, Lp))
            if not is_kappa_type(x):
                rejected.append(x)
        if len(rejected) != 1 or rejected[0][0] != 0 or rejected[0][2] != 0:
            fail("T3 control 3: exactly one of kappa(z/3) f_b(z/3)^{±1} should have a character in <phi_c> and "
                 "be rejected (Lp=%d): %s" % (Lp, rejected))
        print("     Lp=%d a=%d: kappa(z/3): %s  f_b(z/3): %s  f_c(z/3): %s   (coordinates in phi_b, phi_c, phi_d; "
              "%d samples); controls: f_b(z): %s rejected, exponent 2: no character of order 3, "
              "kappa f_b^{±1}: %s rejected" % (Lp, a3, xk, xb, xc, len(samples), c1, rejected[0]))
    ok("T3", "characters of kappa(z/3), f_b(z/3), f_c(z/3) on Gamma' as stated in (R7); three controls passed "
             "at each of the 4 levels")


# ---------------------------------------------------------------- T4
def ligozat(r, N):
    bad = []
    if sum(r.values()) != 0:
        bad.append("L1")
    if sum(d * e for d, e in r.items()) % 24:
        bad.append("L2")
    if sum((N // d) * e for d, e in r.items()) % 24:
        bad.append("L3")
    ex = {}
    for d, e in r.items():
        for p, k in factor(d).items():
            ex[p] = ex.get(p, 0) + k * e
    if any(e % 2 for e in ex.values()):
        bad.append("L4")
    return bad


def part_T4():
    if ligozat({1: 3, 9: -3}, 9) or Fraction(3 - 27, 24) != -1:
        fail("T4: t_9")
    if ligozat({1: 12, 3: -12}, 3) or Fraction(12 - 36, 24) != -1:
        fail("T4: u_b")
    for v in (2, 3, 4):
        r = {3 ** (v - 1): 12, 3 ** v: -12}
        if ligozat(r, 3 ** v) or Fraction(12 * 3 ** (v - 1) - 12 * 3 ** v, 24) != -3 ** (v - 1):
            fail("T4: u_c for v=%d" % v)
        if any(sum(e for d, e in r.items() if n % d == 0) % 3 for n in range(1, 200)):
            fail("T4: pattern of u_c")
    if any(sum(e for d, e in {1: 3, 9: -3}.items() if n % d == 0) % 3 for n in range(1, 100)):
        fail("T4: pattern of t_9")
    if not ligozat({1: 1, 9: -1}, 9):
        fail("T4 control: kappa should not be in F_0(9)")
    ok("T4", "t_9, u_b, u_c: Ligozat's conditions, orders at infinity -1, -1, -3^(v-1), patterns 0; control passed")


# ---------------------------------------------------------------- T5
def part_T5(nmax):
    here = os.path.dirname(os.path.abspath(__file__))
    spec = importlib.util.spec_from_file_location("eisplus_elliptic", os.path.join(here, "eisplus_elliptic.py"))
    if spec is None or spec.loader is None:
        fail("cannot load eisplus_elliptic.py")
    ep = importlib.util.module_from_spec(spec)
    argv = sys.argv
    sys.argv = [argv[0]]
    spec.loader.exec_module(ep)
    sys.argv = argv
    pc, cusp = ep.pc, ep.cusp

    def run(N):
        inv = cusp.cuspidal_group(N)
        cpart = sorted(ep.vp(x, 3) for x in inv if x % 3 == 0)
        M = ep.Module(N, 3, 10)
        ev = M.kernel_invariants(ep.primes_for(N, 3, 6))
        used = 6
        if sum(ev) > sum(cpart):
            ev = M.kernel_invariants(ep.primes_for(N, 3, 12))
            used = 12
        return cpart, ev, used, M

    cpart, ev, used, M27 = run(27)
    if cpart != [1] or ev != [1]:
        fail("T5 validation at N = 27: %s %s" % (cpart, ev))
    if M27.kernel_invariants(ep.primes_for(27, 3, 6), shift=0) != []:
        fail("T5 control at N = 27")
    conf, inc = [], []
    for N in range(9, nmax + 1, 9):
        if not any(l % 3 == 1 for l in factor(N)):
            continue
        cpart, ev, used, _ = run(N)
        if sum(cpart) > sum(ev):
            fail("T5: ord_3 #C(N) exceeds ord_3 #E+ at N=%d" % N)
        good = cpart == ev
        if sum(cpart) == sum(ev) and not good:
            fail("T5: equal orders, different invariants at N=%d" % N)
        (conf if good else inc).append(N)
        print("     N=%4d genus=%3d C(N)[3^inf]=%s E+=%s (%d primes) %s"
              % (N, pc.genus_and_cusps(N)[0], cpart, ev, used, "CONFIRMED" if good else "inconclusive"), flush=True)
    ok("T5", "levels 9 | N <= %d with a prime = 1 mod 3: ord_3 #C(N) <= ord_3 #E+(N) at all of them; equality "
             "(CONFIRMED) at %d levels %s; strict inequality (inconclusive) at %d levels %s"
       % (nmax, len(conf), conf, len(inc), inc))


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    part_T1()
    part_T2()
    part_T3()
    part_T4()
    part_T5(nmax)
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
