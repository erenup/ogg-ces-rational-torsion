#!/usr/bin/env python3
"""check_hecke.py -- exact checks of the elementary identities used in proofs/J1_MAIN_PROOF.md (source checker suite).

Standard library only, exact integer arithmetic, deterministic, no assert, fails closed (exit code 1).

 (H1) §1.4: right multiplication by elements of Gamma_1(p) permutes the r+1 cosets Gamma_1(p) beta, beta in R_r.
 (H2) (1.1) and Lemma 1.1(b) on ALL cusps: <d>_* P_a = P_{a/d}, <d>_* Q_c = Q_{dc},
      T_r P_a = r P_a + P_{a/r},  T_r Q_c = Q_c + r Q_{rc}.      Negative control: wrong formula T_r P_a = (r+1) P_a.
 (H3) Lemma 3.1(a): tau gamma tau^{-1} is integral and in Gamma_1(p) for gamma in Gamma(p^3), tau = (1 1/p; 0 1).
      Negative control: some gamma in Gamma(p) gives a non-integral matrix.
 (H4) §7: delta Gamma_1(p) delta^{-1} = Gamma^1(p) (both inclusions on samples), delta = diag(p,1); and
      gamma' = (a, pb; c/p, d) is congruent to gamma mod 2 (Lemma 5.2(c)).
 (H5) Lemma 2.3: prod_{j mod r} V(zeta_r^j x) = W(x^r), W = prod (1-q^n)^{(U_r e)_n}, in Z[zeta_r][[x]], r = 2,3,5,7.
 (H6) Lemma H on units: for e_n = m(n mod p) [p∤n], e'_n = m(rn mod p): U_r e + B_r e' = e + r e' over Z.
      Negative control: with e' replaced by m(n/r) (inverse diamond) the identity fails for some m.
 (H7) Lemma 5.1: rank of Lambda mod l in F_l^Delta: full for l >= 5, l != p; |Delta|-1 for l = 2, 3 and l = p.
 (H8) (L2): binom(1/2,k) 4^k = (-1)^(k-1) 2 Catalan(k-1) is an integer, k <= 200.
 (H9) §5, §6: p(8B(1/p) - 2B(2/p))/2 = (p-4)/2; 24/gcd(p-1,12) is even; for all primes 5 <= p < 3000.
"""
import sys
import random
from fractions import Fraction
from math import gcd, comb

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def mul(A, B):
    return (A[0] * B[0] + A[1] * B[2], A[0] * B[1] + A[1] * B[3], A[2] * B[0] + A[3] * B[2], A[2] * B[1] + A[3] * B[3])


def inv_det(A):
    """adjugate (inverse times determinant)."""
    return (A[3], -A[1], -A[2], A[0])


def xgcd(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        qt = a // b
        a, b = b, a - qt * b
        x0, x1 = x1, x0 - qt * x1
        y0, y1 = y1, y0 - qt * y1
    return a, x0, y0


def sl2_with_bottom(c, d):
    """a matrix (a b; c d) in SL_2(Z) with the given coprime bottom row."""
    g, x, y = xgcd(c, d)
    if g < 0:
        g, x, y = -g, -x, -y
    if g != 1:
        return None
    # x c + y d = 1  ->  a = y, b = -x :  a d - b c = y d + x c = 1
    return (y, -x, c, d)


def rand_gamma1(p, rng, level=None, kind="G1"):
    """random element of Gamma_1(p) (kind G1), Gamma(level) (kind G), Gamma^1(p) (kind G^1)."""
    while True:
        if kind == "G1":
            c = p * rng.randint(-6, 6)
            d = 1 + p * rng.randint(-6, 6)
        elif kind == "G":
            c = level * rng.randint(-6, 6)
            d = 1 + level * rng.randint(-6, 6)
        else:
            c = rng.randint(-40, 40)
            d = 1 + p * rng.randint(-6, 6)
        if gcd(c, d) != 1:
            continue
        M = sl2_with_bottom(c, d)
        if M is None:
            continue
        a, b, c, d = M
        t = rng.randint(-3, 3)
        if kind == "G1":
            M = (a + t * c, b + t * d, c, d)
            if (M[0] - 1) % p == 0 and M[2] % p == 0 and (M[3] - 1) % p == 0:
                return M
        elif kind == "G":
            # need b = 0 mod level: b + t d with d = 1 mod level -> t = -b mod level
            t = (-b) % level
            M = (a + t * c, b + t * d, c, d)
            if all(x % level == 0 for x in (M[0] - 1, M[1], M[2], M[3] - 1)):
                return M
        else:
            t = (-b) % p
            M = (a + t * c, b + t * d, c, d)
            if (M[0] - 1) % p == 0 and M[1] % p == 0 and (M[3] - 1) % p == 0:
                return M


def sigma(d, p):
    """sigma_d in SL_2(Z), = (d^{-1} *; 0 d) mod p."""
    dd = d % p
    k = 0
    while True:
        low = dd + p * k
        if gcd(p, low) == 1:
            M = sl2_with_bottom(p, low)
            if M is not None:
                return M
        k += 1


def in_gamma1(M, p):
    return M[0] * M[3] - M[1] * M[2] == 1 and (M[0] - 1) % p == 0 and M[2] % p == 0 and (M[3] - 1) % p == 0


def cusp_class(x, y, p):
    g = gcd(x, y)
    x, y = x // g, y // g
    if y % p == 0:
        a = x % p
        return ("P", min(a, p - a))
    c = y % p
    return ("Q", min(c, p - c))


def act(M, x, y):
    return (M[0] * x + M[1] * y, M[2] * x + M[3] * y)


def hecke_reps(r, p):
    reps = [(1, j, 0, r) for j in range(r)]
    reps.append(mul(sigma(r, p), (r, 0, 0, 1)))
    return reps


def cusp_rep(kind, a, p):
    """a reduced fraction x/y representing P_a or Q_a."""
    if kind == "P":
        return (a, p)  # gcd(a,p)=1
    return (1, a)


def main():
    rng = random.Random(20261118)
    primes_p = [5, 7, 11, 13, 17]
    primes_r = [2, 3, 5, 7, 11, 13]
    # (H1)
    for p in primes_p:
        for r in primes_r:
            if r == p:
                continue
            reps = hecke_reps(r, p)
            for B in reps:
                check(B[0] * B[3] - B[1] * B[2] == r, "H1: det")
            for _ in range(12):
                g = rand_gamma1(p, rng)
                perm = []
                for B in reps:
                    M = mul(B, g)
                    hits = []
                    for k, B2 in enumerate(reps):
                        X = mul(M, inv_det(B2))  # = r * M B2^{-1}
                        if all(x % r == 0 for x in X):
                            Y = tuple(x // r for x in X)
                            if in_gamma1(Y, p):
                                hits.append(k)
                    check(len(hits) == 1, "H1: coset not unique p=%d r=%d" % (p, r))
                    perm.append(hits[0] if hits else -1)
                check(sorted(perm) == list(range(r + 1)), "H1: not a permutation p=%d r=%d" % (p, r))
    print("H1 ok")
    # (H2)
    neg_seen = False
    for p in primes_p:
        half = (p - 1) // 2
        for d in range(1, p):
            sd = sigma(d, p)
            check(in_gamma1(mul(sd, sigma(pow(d, -1, p), p)), p), "H2: sigma_d sigma_{1/d} in Gamma_1")
            for a in range(1, half + 1):
                x, y = act(sd, *cusp_rep("P", a, p))
                t = (a * pow(d, -1, p)) % p
                check(cusp_class(x, y, p) == ("P", min(t, p - t)), "H2: <d>P_a p=%d" % p)
                x, y = act(sd, *cusp_rep("Q", a, p))
                t = (a * d) % p
                check(cusp_class(x, y, p) == ("Q", min(t, p - t)), "H2: <d>Q_c p=%d" % p)
        for r in primes_r:
            if r == p:
                continue
            reps = hecke_reps(r, p)
            for a in range(1, half + 1):
                for kind in ("P", "Q"):
                    # several representatives of the same cusp
                    x0, y0 = cusp_rep(kind, a, p)
                    for trial in range(4):
                        g = rand_gamma1(p, rng)
                        x, y = act(g, x0, y0)
                        got = {}
                        for B in reps:
                            cl = cusp_class(*act(B, x, y), p)
                            got[cl] = got.get(cl, 0) + 1
                        exp = {}
                        if kind == "P":
                            t = (a * pow(r, -1, p)) % p
                            exp[("P", a)] = exp.get(("P", a), 0) + r
                            k2 = ("P", min(t, p - t))
                            exp[k2] = exp.get(k2, 0) + 1
                            wrong = {("P", a): r + 1}
                            if got != wrong:
                                neg_seen = True
                        else:
                            t = (a * r) % p
                            exp[("Q", a)] = exp.get(("Q", a), 0) + 1
                            k2 = ("Q", min(t, p - t))
                            exp[k2] = exp.get(k2, 0) + r
                        check(got == exp, "H2: T_%d on %s_%d, p=%d: %s vs %s" % (r, kind, a, p, got, exp))
    check(neg_seen, "H2 negative control: T_r P_a = (r+1) P_a should fail somewhere")
    print("H2 ok")
    # (H3), (H4)
    for p in primes_p:
        bad_seen = False
        for _ in range(40):
            g = rand_gamma1(p, rng, level=p ** 3, kind="G")
            a, b, c, d = g
            ok = c % p == 0 and (d - a) % p == 0 and c % (p * p) == 0 and ((d - a) * p - c) % (p * p) == 0
            check(ok, "H3: integrality p=%d" % p)
            if ok:
                M = (a + c // p, b + ((d - a) * p - c) // (p * p), c, d - c // p)
                check(in_gamma1(M, p), "H3: tau gamma tau^-1 in Gamma_1(%d)" % p)
            g = rand_gamma1(p, rng, level=p, kind="G")
            a, b, c, d = g
            if not (c % (p * p) == 0 and ((d - a) * p - c) % (p * p) == 0):
                bad_seen = True
        check(bad_seen, "H3 negative control p=%d" % p)
        for _ in range(40):
            a, b, c, d = rand_gamma1(p, rng)
            M = (a, p * b, c // p, d)
            check(c % p == 0 and M[0] * M[3] - M[1] * M[2] == 1 and (M[0] - 1) % p == 0 and M[1] % p == 0
                  and (M[3] - 1) % p == 0, "H4: delta Gamma_1 delta^-1 in Gamma^1")
            check(all((x - y) % 2 == 0 for x, y in zip(M, (a, b, c, d))), "H4: gamma' = gamma mod 2")
            a, b, c, d = rand_gamma1(p, rng, kind="G^1")
            M = (a, b // p, c * p, d)
            check(b % p == 0 and in_gamma1(M, p), "H4: delta^-1 Gamma^1 delta in Gamma_1")
    print("H3, H4 ok")

    # (H5) cyclotomic series arithmetic
    def cyc_mul(u, v, r):
        if r == 2:
            return (u[0] * v[0],)
        res = [0] * (2 * r - 3)
        for i, a in enumerate(u):
            if a:
                for j, b in enumerate(v):
                    if b:
                        res[i + j] += a * b
        # reduce: zeta^(r-1) = -(1+...+zeta^(r-2)); zeta^r = 1
        out = [0] * (r - 1)
        for k, a in enumerate(res):
            if not a:
                continue
            k %= r
            if k == r - 1:
                for t in range(r - 1):
                    out[t] -= a
            else:
                out[k] += a
        return tuple(out)

    def zpow(k, r):
        k %= r
        if r == 2:
            return (1,) if k == 0 else (-1,)
        if k == r - 1:
            return tuple([-1] * (r - 1))
        return tuple(1 if t == k else 0 for t in range(r - 1))

    def series_from_exponents(e, D):
        """prod_{n>=1} (1-x^n)^{e_n} mod x^D as a list of ints (e: dict n -> int)."""
        s = [0] * D
        s[0] = 1
        for n in sorted(e):
            k = e[n]
            if k == 0 or n >= D:
                continue
            for _ in range(abs(k)):
                if k > 0:
                    for i in range(D - 1, n - 1, -1):
                        s[i] -= s[i - n]
                else:
                    for i in range(n, D):
                        s[i] += s[i - n]
        return s

    for r in (2, 3, 5, 7):
        D = 12 * r
        for trial in range(3):
            e = {n: rng.randint(-2, 2) for n in range(1, D + 1)}
            V = series_from_exponents(e, D)
            zero = tuple([0] * max(1, r - 1))
            prodser = [zero] * D
            one = zpow(0, r)
            prodser[0] = one
            for j in range(r):
                Vj = [tuple(V[i] * t for t in zpow(i * j, r)) for i in range(D)]
                new = [zero] * D
                for a_i, a in enumerate(prodser):
                    if a == zero:
                        continue
                    for b_i in range(D - a_i):
                        b = Vj[b_i]
                        if b == zero:
                            continue
                        m_ = cyc_mul(a, b, r)
                        new[a_i + b_i] = tuple(x + y for x, y in zip(new[a_i + b_i], m_))
                prodser = new
            Ue = {n: r * e.get(n * r, 0) + (e[n] if n % r else 0) for n in range(1, D // r + 1)}
            W = series_from_exponents(Ue, D // r)
            good = True
            for i in range(D):
                c = prodser[i]
                if i % r:
                    good = good and c == zero
                else:
                    good = good and c[0] == W[i // r] and all(t == 0 for t in c[1:])
            check(good, "H5: norm identity r=%d" % r)
    print("H5 ok")
    # (H6)
    neg = False
    for p in primes_p:
        half = (p - 1) // 2
        for r in primes_r:
            if r == p:
                continue
            for trial in range(5):
                m = {k: rng.randint(-5, 5) for k in range(1, half + 1)}
                mm = lambda n: 0 if n % p == 0 else m[min(n % p, p - n % p)]
                rinv = pow(r, -1, p)
                for n in range(1, 400):
                    lhs = r * mm(n * r) + (mm(n) if n % r else 0) + (mm(n) if n % r == 0 else 0)
                    # e'_{n/r} = m(r * n/r) = m(n)
                    rhs = mm(n) + r * mm(n * r)
                    check(lhs == rhs, "H6: unit Hecke identity")
                    # control: inverse diamond e''_n = m(n/r)
                    lhs2 = r * mm(n * r) + (mm(n) if n % r else 0) + (mm((n // r) * rinv) if n % r == 0 else 0)
                    rhs2 = mm(n) + r * mm(n * rinv)
                    if lhs2 != rhs2:
                        neg = True
    check(neg, "H6 negative control")
    print("H6 ok")

    # (H7)
    def rank_mod(rows, l):
        rows = [[x % l for x in row] for row in rows]
        rk = 0
        ncol = len(rows[0])
        for col in range(ncol):
            piv = None
            for i in range(rk, len(rows)):
                if rows[i][col]:
                    piv = i
                    break
            if piv is None:
                continue
            rows[rk], rows[piv] = rows[piv], rows[rk]
            iv = pow(rows[rk][col], -1, l)
            rows[rk] = [(x * iv) % l for x in rows[rk]]
            for i in range(len(rows)):
                if i != rk and rows[i][col]:
                    f = rows[i][col]
                    rows[i] = [(x - f * y) % l for x, y in zip(rows[i], rows[rk])]
            rk += 1
        return rk

    def lattice_gens(p):
        """generators of Lambda = {m : 12 | sum m, p | sum k^2 m_k} (found by enumeration of a spanning set)."""
        n = (p - 1) // 2
        gens = []
        for k in range(n):
            v = [0] * n
            v[k] = 12 * p
            gens.append(v)
        for k in range(1, n):
            # e_k - t e_0 type vectors: choose (x, y) with x e_0 + y e_k in Lambda
            for x in range(12 * p):
                for y in (1, 2, 3, 4, 6, 12):
                    if (x + y) % 12 == 0 and (x + (k + 1) ** 2 * y) % p == 0:
                        v = [0] * n
                        v[0] = x
                        v[k] = y
                        gens.append(v)
        return gens

    for p in (5, 7, 11, 13, 17, 19):
        n = (p - 1) // 2
        gens = lattice_gens(p)
        for v in gens:
            check(sum(v) % 12 == 0 and sum((k + 1) ** 2 * v[k] for k in range(n)) % p == 0, "H7: generator in Lambda")
        for l in (2, 3, 5, 7, 11, 13, 17, 19, 23):
            rk = rank_mod(gens, l)
            if l in (2, 3) or l == p:
                check(rk == n - 1, "H7: rank of Lambda mod %d at p=%d is %d, expected %d" % (l, p, rk, n - 1))
            else:
                check(rk == n, "H7: rank of Lambda mod %d at p=%d is %d, expected %d" % (l, p, rk, n))
    print("H7 ok")
    # (H8)
    for k in range(1, 201):
        # binom(1/2, k) = (-1)^(k-1) * C(2k-2, k-1) / (k * 2^(2k-1))
        val = Fraction((-1) ** (k - 1) * comb(2 * k - 2, k - 1), k * 2 ** (2 * k - 1)) * 4 ** k
        direct = Fraction(1)
        for i in range(k):
            direct *= Fraction(1, 2) - i
            direct /= (i + 1)
        check(val == direct * 4 ** k and val.denominator == 1
              and val == (-1) ** (k - 1) * 2 * Fraction(comb(2 * k - 2, k - 1), k), "H8: k=%d" % k)
    print("H8 ok")
    # (H9)
    cnt = 0
    for p in range(5, 3000):
        if not is_prime(p):
            continue
        cnt += 1
        B = lambda x: x * x - x + Fraction(1, 6)
        check(p * (8 * B(Fraction(1, p)) - 2 * B(Fraction(2, p))) / 2 == Fraction(p - 4, 2), "H9: order of v, p=%d" % p)
        g = gcd(p - 1, 12)
        check((24 // g) % 2 == 0 and 24 % g == 0, "H9: 24/g even p=%d" % p)
        check(sum((16, -4)) == 12 and (16 * 1 - 4 * 4) % p == 0, "H9: u_* in Lambda")
    print("H9 ok (%d primes)" % cnt)
    if FAIL:
        print("RESULT: FAIL (%d)" % len(FAIL))
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
