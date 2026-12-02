#!/usr/bin/env python3
"""Prints the list "N,M" of all pairs with 5 <= N < 1000, genus of X_1(N) at most 10, M | N.

The genus is 1 + mu/12 - cusps/2 with mu the index of the image of Gamma_1(N) in PSL_2(Z) and cusps the number of
cusps. Levels N >= 1000 are not scanned; PROOF.md (7.3) shows that their genus exceeds 10. Standard library only.
"""
from math import gcd
def phi(n): return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)
def genus(N):
    index = N * N
    m = N; q = 2; ps = set()
    while m > 1:
        if m % q == 0: ps.add(q); m //= q
        else: q += 1
    for q in ps: index = index // (q * q) * (q * q - 1)
    mu = index // 2
    cusps = sum(phi(d) * phi(N // d) for d in range(1, N + 1) if N % d == 0) // 2
    return 1 + mu // 12 - cusps // 2 if (mu % 12 == 0 and cusps % 2 == 0) else (12 + mu - 6 * cusps) / 12
out = []
for N in range(5, 1000):
    g = genus(N)
    if g <= 10:
        out.extend("%d,%d" % (N, M) for M in range(1, N + 1) if N % M == 0)
print(" ".join(out))
