#!/usr/bin/env python3
"""The arithmetic of statements (C1) and (C3) for primes p = 7 mod 8, by enumeration.

For each prime p the program
  1. realises the 24 units of the Hurwitz order as matrices modulo p (i -> (0,-1;1,0), j -> (a,b;b,-a) with
     a^2 + b^2 = -1 mod p, k = ij, and the sixteen (+-1 +-i +-j +-k)/2), checks that they form a group of order 24
     with -1 as only element of order two, and lets them act on the p + 1 lines of F_p^2;
  2. lists the orbits; an orbit of length 12/k is a point x with k_x = k (k = half the order of the stabilizer);
  3. checks k_x in {1, 3}, sum of 1/k_x = (p + 1)/12, and that k = 3 occurs exactly when p = 1 mod 3;
  4. builds the graph with two vertices Z, Z' joined, for each x, by a path with k_x edges, solves the Laplace
     equation L f = 1_Z' - 1_Z over the rationals, and takes the order of 1_Z' - 1_Z in the group of the graph as
     the least m for which m f is integral up to a constant;
  5. checks order = lambda (p + 1)/12 with lambda = 3 or 1, that its 2-adic valuation is that of n = (p^2 - 1)/24,
     and that the order does not divide n/2.

Usage: orbits.py BOUND      (all primes p = 7 mod 8 below BOUND; BOUND at least 8)
       orbits.py planted    (a wrong input that must be refused)
Standard library only; no file is read or written.
"""
import sys
from fractions import Fraction
from math import gcd


def fail(msg):
    print("REFUSED: " + msg)
    sys.exit(1)


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def mul(x, y, p):
    return ((x[0] * y[0] + x[1] * y[2]) % p, (x[0] * y[1] + x[1] * y[3]) % p,
            (x[2] * y[0] + x[3] * y[2]) % p, (x[2] * y[1] + x[3] * y[3]) % p)


def units(p):
    a = b = None
    for x in range(p):
        for y in range(p):
            if (x * x + y * y + 1) % p == 0:
                a, b = x, y
                break
        if a is not None:
            break
    if a is None:
        fail("no solution of a^2 + b^2 = -1")
    one = (1, 0, 0, 1)
    qi = (0, p - 1, 1, 0)
    qj = (a, b, b, (p - a) % p)
    qk = mul(qi, qj, p)
    if mul(qi, qi, p) != (p - 1, 0, 0, p - 1) or mul(qj, qj, p) != (p - 1, 0, 0, p - 1):
        fail("i or j does not square to -1")
    if mul(qj, qi, p) != tuple((p - t) % p for t in qk):
        fail("i and j do not anticommute")
    half = (p + 1) // 2
    result = set()
    for base in (one, qi, qj, qk):
        result.add(base)
        result.add(tuple((p - t) % p for t in base))
    for s0 in (1, -1):
        for s1 in (1, -1):
            for s2 in (1, -1):
                for s3 in (1, -1):
                    result.add(tuple((half * (s0 * one[t] + s1 * qi[t] + s2 * qj[t] + s3 * qk[t])) % p
                                     for t in range(4)))
    if len(result) != 24:
        fail("the unit group does not have 24 elements")
    for x in result:
        for y in result:
            if mul(x, y, p) not in result:
                fail("the units are not closed under multiplication")
    involutions = [x for x in result if x != one and mul(x, x, p) == one]
    if involutions != [(p - 1, 0, 0, p - 1)]:
        fail("-1 is not the only element of order two")
    return sorted(result)


def line(v, p):
    x, y = v
    if y % p:
        inv = pow(y, p - 2, p)
        return ((x * inv) % p, 1)
    if x % p == 0:
        fail("zero vector")
    return (1, 0)


def orbit_lengths(p, group):
    seen = set()
    lengths = []
    points = [(x, 1) for x in range(p)] + [(1, 0)]
    for start in points:
        if start in seen:
            continue
        orbit = set()
        for g in group:
            image = line(((g[0] * start[0] + g[1] * start[1]) % p, (g[2] * start[0] + g[3] * start[1]) % p), p)
            orbit.add(image)
        seen |= orbit
        lengths.append(len(orbit))
    if len(seen) != p + 1:
        fail("the orbits do not cover the lines")
    return lengths


def order_in_graph(ks):
    # vertices: 0 = Z, 1 = Z', then the inner vertices of the paths
    edges = []
    count = 2
    for k in ks:
        previous = 0
        for step in range(1, k):
            edges.append((previous, count))
            previous = count
            count += 1
        edges.append((previous, 1))
    lap = [[Fraction(0)] * count for _ in range(count)]
    for u, v in edges:
        lap[u][u] += 1
        lap[v][v] += 1
        lap[u][v] -= 1
        lap[v][u] -= 1
    # solve lap f = e_1 - e_0 with f(0) = 0: drop row and column 0
    size = count - 1
    rows = [[lap[r][c] for c in range(1, count)] + [Fraction(1 if r == 1 else 0)] for r in range(1, count)]
    for col in range(size):
        pivot = None
        for r in range(col, size):
            if rows[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            fail("the graph is not connected")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = rows[col][col]
        rows[col] = [t / scale for t in rows[col]]
        for r in range(size):
            if r != col and rows[r][col] != 0:
                factor = rows[r][col]
                rows[r] = [x - factor * y for x, y in zip(rows[r], rows[col])]
    solution = [Fraction(0)] + [rows[r][size] for r in range(size)]
    # verify the solution in the full system
    for r in range(count):
        value = sum(lap[r][c] * solution[c] for c in range(count))
        want = 1 if r == 1 else (-1 if r == 0 else 0)
        if value != want:
            fail("the Laplace equation is not solved")
    m = 1
    for value in solution:
        m = m * value.denominator // gcd(m, value.denominator)
    return m


def valuation2(n):
    if n <= 0:
        fail("valuation of a non-positive number")
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def check(p, planted=False):
    group = units(p)
    lengths = orbit_lengths(p, group)
    ks = []
    for length in lengths:
        if 12 % length:
            fail("orbit length %d does not divide 12 at p = %d" % (length, p))
        ks.append(12 // length)
    if planted:
        ks[0] = 2
    if any(k not in (1, 3) for k in ks):
        fail("a thickness other than 1 or 3 at p = %d" % p)
    total = sum(Fraction(1, k) for k in ks)
    if total != Fraction(p + 1, 12):
        fail("the sum of 1/k is not (p + 1)/12 at p = %d" % p)
    threes = ks.count(3)
    if (threes > 0) != (p % 3 == 1):
        fail("thickness 3 does not match p mod 3 at p = %d" % p)
    lam = 3 if p % 3 == 1 else 1
    order = order_in_graph(ks)
    if Fraction(order) != lam * Fraction(p + 1, 12):
        fail("the order is not lambda (p + 1)/12 at p = %d" % p)
    if (p * p - 1) % 24:
        fail("24 does not divide p^2 - 1")
    n = (p * p - 1) // 24
    if valuation2(order) != valuation2(n) or valuation2(n) != valuation2(p + 1) - 2 or valuation2(n) < 1:
        fail("the 2-adic valuations do not agree at p = %d" % p)
    if (n // 2) % order == 0:
        fail("the order divides n/2 at p = %d" % p)
    return ks.count(1), threes, order, n


def main(argv):
    if len(argv) == 2 and argv[1] == "planted":
        check(31, planted=True)
        print("ACCEPTED: a planted thickness 2")
        sys.exit(3)
    if len(argv) != 2 or not argv[1].isdigit():
        print("usage: orbits.py BOUND | orbits.py planted")
        sys.exit(2)
    bound = int(argv[1])
    if bound < 8:
        fail("the bound must be at least 8: there is no prime of the class below it")
    done = 0
    for p in range(7, bound):
        if p % 8 == 7 and is_prime(p):
            ones, threes, order, n = check(p)
            done += 1
            if p < 100 or done % 200 == 0:
                print("p=%d points_k1=%d points_k3=%d order_of_sp_c=%d n=%d" % (p, ones, threes, order, n))
    print("primes_checked=%d below %d" % (done, bound))
    print("STATUS=ALL_HOLD")


main(sys.argv)
