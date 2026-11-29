#!/usr/bin/env python3
"""SCREENING ONLY (floating point).  Image on the elliptic curve 91b1: y^2 + y = x^3 + x^2 - 7x + 5 of the
elliptic-point divisor Z_0 = [19] + [-19] - [33] - [-33] of X_0(91), where [B] is the point
tau_B = (-B + sqrt(-3))/182 of H (elliptic of order 3 for Gamma_0(91)).  Not a proof of anything."""
import cmath, math
from fractions import Fraction

A4, A6 = -7, 5          # y^2 + y = x^3 + x^2 + A4 x + A6


def f(x, p):
    return (x * x * x + x * x + A4 * x + A6) % p


def ap(p):
    if p == 2:
        return 2 + 1 - (1 + sum(1 for x in range(2) for y in range(2) if (y * y + y - f(x, 2)) % 2 == 0))
    s = 0
    for x in range(p):
        v = (4 * f(x, p) + 1) % p
        if v:
            s += 1 if pow(v, (p - 1) // 2, p) == 1 else -1
    return -s


NT = 4000
sieve = list(range(NT + 1))
primes = []
for i in range(2, NT + 1):
    if sieve[i] == i:
        primes.append(i)
        for k in range(i * i, NT + 1, i):
            if sieve[k] == k:
                sieve[k] = i
a = [0] * (NT + 1)
a[1] = 1
apv = {p: ap(p) for p in primes}
for n in range(2, NT + 1):
    p = sieve[n]
    m, k = n, 0
    while m % p == 0:
        m //= p
        k += 1
    if m > 1:
        a[n] = a[m] * a[n // m]
    else:
        if p in (7, 13):
            a[n] = apv[p] ** k
        elif k == 1:
            a[n] = apv[p]
        else:
            a[n] = apv[p] * a[n // p] - p * a[n // (p * p)]
print("a_p for p = 2,3,5,7,11,13,17:", [apv[p] for p in (2, 3, 5, 7, 11, 13, 17)])


def phi(tau):
    q = cmath.exp(2j * math.pi * tau)
    s, qn = 0j, 1 + 0j
    for n in range(1, NT + 1):
        qn *= q
        s += a[n] / n * qn
    return s


def agm(x, y):
    for _ in range(60):
        x, y = (x + y) / 2, math.sqrt(x * y)
    return x


# periods (Cohen, Algorithm 7.4.7, case Delta < 0); b2 = 4, b4 = -14, b6 = 21
b2, b4, b6 = 4, 2 * A4, 1 + 4 * A6
lo, hi = -10.0, 10.0
g = lambda x: 4 * x ** 3 + b2 * x * x + 2 * b4 * x + b6
for _ in range(200):
    mid = (lo + hi) / 2
    if g(mid) > 0:
        hi = mid
    else:
        lo = mid
e1 = (lo + hi) / 2
aa = 3 * e1 + b2 / 4
bb = math.sqrt(3 * e1 * e1 + (b2 / 2) * e1 + b4 / 2)
w1 = 2 * math.pi / agm(2 * math.sqrt(bb), math.sqrt(2 * bb + aa))
w2 = -w1 / 2 + 1j * math.pi / agm(2 * math.sqrt(bb), math.sqrt(2 * bb - aa))
print("real root e1 = %.12f, omega_1 = %.12f, omega_2 = %s" % (e1, w1, w2))

# sanity: a period of f.  gamma = (a b; 91 c d) in Gamma_0(91), tau* = (-d + i)/(91c) -> (a + i)/(91c)
def period(aa_, bb_, cc_, dd_):
    t0 = complex(-dd_, 1) / cc_
    t1 = complex(aa_, 1) / cc_
    return phi(t1) - phi(t0)

for (pa, pb, pc_, pd) in ((1, 0, 91, 1), (2, 1, 91, 46), (3, 1, 182, 61), (5, 1, 91, 19)):
    if pa * pd - pb * pc_ != 1:
        print("bad matrix", pa, pb, pc_, pd)
        continue
    P = period(pa, pb, pc_, pd)
    # coordinates in the basis (w1, w2)
    y = P.imag / w2.imag
    x = (P.real - y * w2.real) / w1
    print("period of gamma=(%d %d; %d %d): %.10f %+.10fi  = %.8f*w1 + %.8f*w2" % (pa, pb, pc_, pd, P.real, P.imag, x, y))


def wp(z):
    """Weierstrass P and P' for the lattice Z w1 + Z w2"""
    tau = w2 / w1
    if tau.imag < 0:
        tau = -tau
    q = cmath.exp(2j * math.pi * tau)
    u = cmath.exp(2j * math.pi * z / w1)
    s = 1 / 12 + u / (1 - u) ** 2
    sp = u * (1 + u) / (1 - u) ** 3
    qn = 1
    for n in range(1, 80):
        qn *= q
        s += qn * u / (1 - qn * u) ** 2 + (qn / u) / (1 - qn / u) ** 2 - 2 * qn / (1 - qn) ** 2
        sp += qn * u * (1 + qn * u) / (1 - qn * u) ** 3 - (qn / u) * (1 + qn / u) / (1 - qn / u) ** 3
    c = (2j * math.pi / w1)
    return c * c * s, c ** 3 * sp


def point(z):
    P, Pp = wp(z)
    x = P - b2 / 12
    y = (Pp - 1) / 2          # 2y + a1 x + a3 = wp'
    return x, y


def tauB(B):
    return complex(-B, math.sqrt(3)) / 182


vals = {B: phi(tauB(B)) for B in (19, -19, 33, -33)}
for B in vals:
    print("phi(tau_%d) = %.12f %+.12fi" % (B, vals[B].real, vals[B].imag))
z0 = vals[19] + vals[-19] - vals[33] - vals[-33]
print("z_0 = %.12f %+.3ei ;  z_0/omega_1 = %.12f" % (z0.real, z0.imag, z0.real / w1))
x0, y0 = point(z0)
print("point of Z_0 on 91b1: x = %s, y = %s" % (x0, y0))
for B in (19, 33):
    xb, yb = point(vals[B])
    print("Heegner point phi(tau_%d): x = %s, y = %s" % (B, xb, yb))


# exact multiples of G = (-1, 3) and torsion (1, 0)
def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and y1 + y2 + 1 == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + 2 * x1 + A4) / (2 * y1 + 1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam * x1
    x3 = lam * lam - 1 - x1 - x2
    y3 = -(lam * x3 + nu) - 1
    return (x3, y3)


G = (Fraction(-1), Fraction(3))
T = (Fraction(1), Fraction(0))
t3 = add(add(T, T), T)
print("3*(1,0) =", t3, " (None means the point at infinity)")
best = []
for m in range(-12, 13):
    P = None
    for _ in range(abs(m)):
        P = add(P, G)
    if m < 0 and P is not None:
        P = (P[0], -P[1] - 1)
    for t, Tt in ((0, None), (1, T), (2, add(T, T))):
        R = add(P, Tt)
        if R is None:
            d = abs(1 / x0) if abs(x0) > 1e6 else 9e9
        else:
            d = abs(complex(float(R[0]), 0) - x0) + abs(complex(float(R[1]), 0) - y0)
        best.append((d, m, t, R))
best.sort(key=lambda r: r[0])
for d, m, t, R in best[:4]:
    print("candidate: Z_0 -> %d*G + %d*T = %s   (distance %.3e)" % (m, t, R, d))
