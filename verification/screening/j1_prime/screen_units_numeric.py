#!/usr/bin/env python3
"""SCREENING ONLY (floating point). Numerical sanity checks of the transformation behaviour of
E_k(z) = q^{p B_2(k/p)/2} prod_{n>0, n = +-k mod p} (1 - q^n) under Gamma_0(p), Gamma_1(p).
Not part of any proof."""
import cmath, math, random, sys

def B2(x):
    x = x - math.floor(x)
    return x * x - x + 1.0 / 6

def E(k, p, z):
    q = cmath.exp(2j * cmath.pi * z)
    val = cmath.exp(2j * cmath.pi * z * (p * B2(k / p) / 2))
    n = 1
    aq = abs(q)
    N = int(40 / max(1e-9, -math.log(aq))) + 5
    kk = k % p
    for n in range(1, N):
        r = n % p
        if r == kk or r == (p - kk) % p:
            val *= (1 - q ** n)
    return val

def rand_gamma(p, d_res, rng):
    """random (a b; c d) in Gamma_0(p) with d = d_res mod p (small entries)."""
    while True:
        c = p * rng.randint(1, 3) * rng.choice([1, -1])
        d = d_res + p * rng.randint(-2, 2)
        if d == 0 or math.gcd(c, d) != 1:
            continue
        # a d - b c = 1
        a = pow(d, -1, abs(c)) if abs(c) > 1 else 1
        if (a * d - 1) % c != 0:
            continue
        b = (a * d - 1) // c
        return a, b, c, d

def sgn(a, b, c, d):
    m = (a % 2, b % 2, c % 2, d % 2)
    even = {(1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 0)}
    return 1 if m in even else -1

def act(g, z):
    a, b, c, d = g
    return (a * z + b) / (c * z + d)

rng = random.Random(20261118)
worst = 0.0
for p in (5, 7, 11, 13, 17):
    half = (p - 1) // 2
    # (i) E_k(gamma z) / E_{k a}(z) is a constant of absolute value 1, independent of z
    for trial in range(6):
        dres = rng.randint(1, p - 1)
        g = rand_gamma(p, dres, rng)
        a = g[0]
        for k in range(1, half + 1):
            vals = []
            for _ in range(3):
                z = complex(rng.uniform(-0.5, 0.5), rng.uniform(0.7, 1.2))
                vals.append(E(k, p, act(g, z)) / E(k * a, p, z))
            dev = max(abs(v - vals[0]) for v in vals) + abs(abs(vals[0]) - 1)
            worst = max(worst, dev)
    # (ii) v = E_1^8 E_2^{-2} has character sgn on Gamma_1(p); u = v^2 invariant
    for trial in range(8):
        g = rand_gamma(p, 1, rng)
        z = complex(rng.uniform(-0.5, 0.5), rng.uniform(0.7, 1.2))
        w = act(g, z)
        ratio = (E(1, p, w) ** 8 * E(2, p, w) ** -2) / (E(1, p, z) ** 8 * E(2, p, z) ** -2)
        worst = max(worst, abs(ratio - sgn(*g)))
    # (iii) random m with 12 | sum m, p | sum k^2 m_k: invariant; with sum = 6 mod 12: character sgn;
    #       with sum m = 4 mod 12 (and p | sum k^2 m): a cube root of unity different from 1 for some gamma
    for target, expect in ((0, 'inv'), (6, 'sgn'), (4, 'ord3')):
        for trial in range(4):
            m = [rng.randint(-3, 3) for _ in range(half)]
            # adjust m_1, m_2 to meet the two conditions (needs p >= 5)
            for x in range(-12 * p, 12 * p):
                y_found = None
                for y in range(-12 * p, 12 * p):
                    mm = m[:]
                    mm[0] += x; mm[1] += y
                    if sum(mm) % 12 == target and sum((k + 1) ** 2 * mm[k] for k in range(half)) % p == 0:
                        y_found = y; break
                if y_found is not None:
                    m[0] += x; m[1] += y_found; break
            seen_nontriv = False
            for t2 in range(6):
                g = rand_gamma(p, 1, rng)
                z = complex(rng.uniform(-0.5, 0.5), rng.uniform(0.7, 1.2))
                w = act(g, z)
                ratio = 1
                for k in range(half):
                    ratio *= (E(k + 1, p, w) / E(k + 1, p, z)) ** m[k]
                if expect == 'inv':
                    worst = max(worst, abs(ratio - 1))
                elif expect == 'sgn':
                    worst = max(worst, abs(ratio - sgn(*g)))
                else:
                    worst = max(worst, abs(ratio ** 3 - 1))
                    if abs(ratio - 1) > 1e-6:
                        seen_nontriv = True
            if expect == 'ord3' and not seen_nontriv:
                print("note: p=%d ord3 case saw only trivial values" % p)
    print("p=%d done, worst deviation so far %.3e" % (p, worst))
print("SCREENING RESULT:", "consistent" if worst < 1e-7 else "INCONSISTENT", "(worst %.3e)" % worst)
