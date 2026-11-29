#!/usr/bin/env python3
"""Exact computation of the rational cuspidal divisor class group C(N) of X_0(N), and a test
of Theorem 1 of proofs/MAIN_PROOF.md (Corollary B of proofs/SELF_CONTAINED_PROOF.md) against
Cremona's table of elliptic curves (N < 10000).

C(N) = (degree-0 rational cuspidal divisors) / (divisors of eta quotients on Gamma_0(N)).
Ingredients (Ligozat): for d | N there are phi(gcd(d, N/d)) cusps of level d, forming one
Galois orbit; the order of eta(delta z) at each of them is
        N * gcd(d,delta)^2 / (24 * gcd(d, N/d) * d * delta);
prod eta(delta z)^{r_delta} is a modular function on Gamma_0(N) iff
        sum r = 0, sum delta r = 0 mod 24, sum (N/delta) r = 0 mod 24, prod delta^r a square.

Why the computed group is C(N) itself and not only a group that surjects onto it: every
rational function on X_0(N) whose divisor is supported on the cusps is a constant times an
eta quotient prod eta(delta z)^{r_delta} with integers r_delta satisfying the four conditions
above.  A proof is given in proofs/MAIN_PROOF.md, Lemma 1.1; see also H. Yoo, "The rational
cuspidal divisor class group of X_0(N)", arXiv:1908.06411, Section 2.  (The second and third
conditions are forced by the orders at the cusps infinity and 0; the fourth by the formula for
the character of an eta quotient.  If the fourth condition were dropped the lattice of units
could only grow by a subgroup of 2-power index, so the odd part of the result does not depend
on it.  The 2-primary part of the result does depend on it: the fourth condition is necessary
for invariance under Gamma_0(N), because under the first three conditions the eta quotient
transforms by the character d -> (s/d), s = prod delta^r (Newman; Gordon-Hughes-Newman), which
is trivial only if s is a square; this is part of Lemma 1.1 of proofs/MAIN_PROOF.md.  The
function cuspidal_group below imposes all four conditions, so its result is C(N) itself, also
at the prime 2.  (public variant, second revision: this remark; no change of code.))

Test of Theorem 1.  If E is the Gamma_0(N)-optimal curve of its class, then E(Q)_tors embeds
in J_0(N)(Q)_tors.  So for every prime p >= 5 dividing #E(Q)_tors, Theorem 1 predicts
p | #C(N).  Cases with p^2 | N are the new cases; cases with p^2 ∤ N are covered by Yoo.

Usage: python3 -I -O check_cuspidal.py <path to cremona allcurves file>
Python standard library only; no assert; fails closed.
"""
import sys
from fractions import Fraction
from math import gcd, isqrt


def fail(msg):
    print("FAIL:", msg)
    print("RESULT: FAIL")
    sys.exit(1)


def divisors(n):
    ds = [d for d in range(1, isqrt(n) + 1) if n % d == 0]   # (public patch: isqrt instead of n ** 0.5)
    return sorted(set(ds + [n // d for d in ds]))


def factor(n):
    f = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            f[q] = f.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def phi(n):
    r = n
    for q in factor(n):
        r = r // q * (q - 1)
    return r


def val(n, q):
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def impose(basis, func, m):
    """sublattice {v in span(basis) : func(v) = 0 mod m}; basis = list of integer vectors"""
    basis = [list(b) for b in basis]
    c = [func(b) % m for b in basis]
    while True:
        nz = [i for i in range(len(basis)) if c[i] != 0]
        if len(nz) <= 1:
            break
        i = min(nz, key=lambda t: c[t])
        for k in nz:
            if k == i:
                continue
            qq = c[k] // c[i]
            basis[k] = [x - qq * y for x, y in zip(basis[k], basis[i])]
            c[k] = func(basis[k]) % m
    nz = [i for i in range(len(basis)) if c[i] != 0]
    if nz:
        i = nz[0]
        mult = m // gcd(m, c[i])
        basis[i] = [mult * x for x in basis[i]]
        if func(basis[i]) % m != 0:
            fail("impose: internal error")
    return basis


def det_bareiss(M):
    """exact determinant of a square integer matrix (fraction-free elimination)"""
    A = [list(r) for r in M]
    n = len(A)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
            A[i][k] = 0
        prev = A[k][k]
    return sign * A[n - 1][n - 1] if n else 1


def cyclic_factors(M):
    """Z^n / (row lattice of the nonsingular square integer matrix M) as a list of cyclic orders.

    The row lattice contains D Z^n, D = |det M|, so the quotient can be computed from the
    matrix modulo D: diagonalise over Z/D by unimodular row and column operations; the
    quotient is the product of Z/gcd(a_i, D) over the diagonal entries a_i."""
    n = len(M)
    D = abs(det_bareiss(M))
    if D == 0:
        fail("singular divisor matrix")
    if D == 1:
        return [], 1
    A = [[x % D for x in r] for r in M]
    out = []
    for k in range(n):
        while True:
            # choose a nonzero entry of minimal value in the remaining block as pivot
            best = None
            for i in range(k, n):
                for j in range(k, n):
                    v = A[i][j]
                    if v != 0 and (best is None or v < A[best[0]][best[1]]):
                        best = (i, j)
            if best is None:
                break
            i, j = best
            A[k], A[i] = A[i], A[k]
            for row in A:
                row[k], row[j] = row[j], row[k]
            piv = A[k][k]
            clean = True
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    qq = A[i][k] // piv
                    A[i] = [(x - qq * y) % D for x, y in zip(A[i], A[k])]
                    if A[i][k] != 0:
                        clean = False
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    qq = A[k][j] // piv
                    for row in A:
                        row[j] = (row[j] - qq * row[k]) % D
                    if A[k][j] != 0:
                        clean = False
            if clean:
                break
        a = A[k][k] if k < n else 0
        out.append(gcd(a, D))
    # check: the product of the cyclic orders must be D
    prod = 1
    for c in out:
        prod *= c
    if prod != D:
        fail("cyclic_factors: product of cyclic orders %d differs from |det| %d" % (prod, D))
    return [c for c in out if c != 1], D


def invariant_factors(cyc):
    """convert a list of cyclic orders into invariant factors d_1 | d_2 | ..."""
    primary = {}
    for c in cyc:
        for q, e in factor(c).items():
            primary.setdefault(q, []).append(q ** e)
    k = max((len(v) for v in primary.values()), default=0)
    inv = [1] * k
    for q, lst in primary.items():
        lst = sorted(lst, reverse=True)
        for i, x in enumerate(lst):
            inv[k - 1 - i] *= x
    return sorted(inv)


def cuspidal_group(N):
    """invariant factors (nontrivial ones) of C(N), as a sorted list"""
    ds = divisors(N)
    n = len(ds)
    if n == 1:
        return []
    idx = {d: i for i, d in enumerate(ds)}
    primes = sorted(factor(N))
    iN = idx[N]
    basis = []
    for i in range(n):
        if i == iN:
            continue
        v = [0] * n
        v[i] = 1
        v[iN] = -1
        basis.append(v)
    basis = impose(basis, lambda r: sum(ds[i] * r[i] for i in range(n)), 24)
    basis = impose(basis, lambda r: sum((N // ds[i]) * r[i] for i in range(n)), 24)
    for q in primes:
        basis = impose(basis, lambda r, q=q: sum(val(ds[i], q) * r[i] for i in range(n)), 2)
    # verify the conditions on the final basis
    for r in basis:
        if sum(r) != 0:
            fail("weight condition")
        if sum(ds[i] * r[i] for i in range(n)) % 24 != 0:
            fail("order at infinity")
        if sum((N // ds[i]) * r[i] for i in range(n)) % 24 != 0:
            fail("order at zero")
        for q in primes:
            if sum(val(ds[i], q) * r[i] for i in range(n)) % 2 != 0:
                fail("square condition")
    order = [[Fraction(N * gcd(d, dl) ** 2, 24 * gcd(d, N // d) * d * dl) for dl in ds] for d in ds]
    cusps = [phi(gcd(d, N // d)) for d in ds]
    rows = []
    for r in basis:
        dv = []
        for a in range(n):
            s = sum(order[a][b] * r[b] for b in range(n))
            if s.denominator != 1:
                fail("non-integral order of an eta quotient at a cusp, N=%d" % N)
            dv.append(s.numerator)
        if sum(cusps[a] * dv[a] for a in range(n)) != 0:
            fail("degree of a principal divisor is not zero, N=%d" % N)
        rows.append([dv[a] for a in range(n) if a != iN])
    if len(rows) != n - 1:
        fail("rank of the unit lattice is not sigma_0(N) - 1, N=%d" % N)
    cyc, _ = cyclic_factors(rows)
    return invariant_factors(cyc)


def group_order(inv):
    o = 1
    for x in inv:
        o *= x
    return o


def parse_cremona(path):
    classes = {}
    with open(path, "r", encoding="ascii", errors="replace") as fh:
        for line in fh:
            parts = line.split()
            if len(parts) < 6:
                continue
            N = int(parts[0])
            cl = parts[1]
            num = int(parts[2])
            tors = int(parts[-1])
            rank = int(parts[-2])
            classes.setdefault((N, cl), {})[num] = (tors, rank)
    return classes


def main():
    if len(sys.argv) != 2:
        fail("usage: check_cuspidal.py <cremona allcurves file>")
    classes = parse_cremona(sys.argv[1])
    if len(classes) < 30000:
        fail("Cremona table looks incomplete: %d classes" % len(classes))

    # 1. validation of the cuspidal group computation
    genus0 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 25]
    for N in genus0:
        if group_order(cuspidal_group(N)) != 1:
            fail("C(N) should be trivial for genus-0 level %d" % N)
    genus1 = [11, 14, 15, 17, 19, 20, 21, 24, 27, 32, 36, 49]
    for N in genus1:
        t = classes[(N, "a")][1][0]
        o = group_order(cuspidal_group(N))
        if o != t:
            fail("genus-1 level %d: |C(N)| = %d but X_0(N)(Q)_tors has order %d" % (N, o, t))
    for q in [5, 7, 11, 13, 17, 23, 29, 37, 41, 43, 59, 61, 73, 97, 101, 113]:
        num = Fraction(q - 1, 12).numerator
        if cuspidal_group(q) != ([num] if num != 1 else []):
            fail("prime level %d: C(N) is not cyclic of order num((N-1)/12)" % q)
    print("validation: |C(N)| = 1 for the 15 genus-0 levels; |C(N)| = #X_0(N)(Q)_tors for the 12 "
          "genus-1 levels (Cremona table); C(p) cyclic of order num((p-1)/12) for 16 primes")
    for N in [25, 49, 50, 75, 121, 125, 169, 175, 250, 343, 625]:
        print("   C(%d) invariants: %s" % (N, cuspidal_group(N)))
    if group_order(cuspidal_group(125)) != 25:
        fail("|C(125)| should be 25 (Poulakis)")

    # 2. the test against the Cremona table
    cache = {}
    new_cases = []
    old_cases = 0
    violations = []
    ctl_violations = 0
    for (N, cl) in sorted(classes):
        cur = classes[(N, cl)]
        opt = 3 if (N, cl) == (990, "h") else 1
        if opt not in cur:
            fail("missing optimal curve in class %d%s" % (N, cl))
        tors = cur[opt][0]
        for p in (5, 7, 11, 13):
            if tors % p != 0:
                continue
            if N not in cache:
                cache[N] = cuspidal_group(N)
            inv = cache[N]
            ok = any(x % p == 0 for x in inv)
            if not ok:
                violations.append((N, cl, p))
            if N % (p * p) == 0:
                new_cases.append((N, cl, p, tors, inv))
            else:
                old_cases += 1
            # negative control: the same test with the cuspidal group of level N/q, q a prime
            # divisor of N (a wrong group), must fail at least sometimes
            fN = factor(N)
            q0 = max(fN)
            M = N // q0
            if M not in cache:
                cache[M] = cuspidal_group(M)
            if not any(x % p == 0 for x in cache[M]):
                ctl_violations += 1
    print("optimal curves with a rational point of prime order p >= 5: %d with p^2 ∤ N (Yoo's range), "
          "%d with p^2 | N (new range)" % (old_cases, len(new_cases)))
    for (N, cl, p, tors, inv) in new_cases:
        print("   new range: %d%s1  p=%d  torsion=%d  C(N) invariants %s" % (N, cl, p, tors, inv))
    if violations:
        fail("prediction of Theorem 1 violated: %s" % violations[:10])
    if ctl_violations == 0:
        fail("negative control: the test never fails with a wrong cuspidal group")
    print("prediction p | #C(N) holds in all %d cases; negative control (group of level N/q) "
          "fails in %d cases, as it should" % (old_cases + len(new_cases), ctl_violations))
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
