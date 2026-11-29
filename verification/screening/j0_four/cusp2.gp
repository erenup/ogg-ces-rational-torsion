\\ C(N), K(N) (2-primary) by independent code.  Usage: read after ms.gp
restrictop(Bm, A) = { my(X = matsolve(Bm~*Bm, Bm~*(A*Bm))); if (denominator(X) != 1, error("restrict not integral")); X; }
\\ structure of L/Z^n for a lattice L (columns) containing Z^n
grp(L) = { my(S = matsnf(matsolve(L, matid(#L)))); [x | x <- S, x != 1]; }
grp2(L) = { my(S = grp(L)); vecsort([valuation(x, 2) | x <- S, valuation(x, 2) > 0]); }
latsum(A, B) = { my(M = concat(A, B), d = denominator(M)); mathnf(M*d)/d; }
setup(N, nl) = {
  my(MS = MSinit(N), B, H1, g2, Iota, Ts = List(), ls = List(), l = 2);
  B = bdF(MS); H1 = matkerint(B); g2 = #H1;
  Iota = restrictop(H1, iotaF(MS));
  forprime(l = 3, 1000, if (#ls >= nl, break); if (N % l, listput(ls, l); listput(Ts, heckeF(MS, l))));
  [MS, H1, Iota, Vec(ls), Vec(Ts)];
}
\\ classes of the rational cuspidal divisors D_d (d | N, d != N) as vectors in Q^{2g} (coordinates in basis H1)
cuspclasses(D) = {
  my(MS = D[1], H1 = D[2], N = MS[1], l = D[4][1], Tl = D[5][1], TH, res = List(), Bd = bdF(MS));
  TH = restrictop(H1, Tl);
  fordiv(N, d, if (d == N, next);
    my(g = gcd(d, N/d), gam = vector(#MS[2][1]), cnt = 0, w, w2, y);
    for (a = 0, max(g,1)-1, if (gcd(a, g) == 1 || g == 1,
      \\ representative a'/d with a' = a mod g, gcd(a', d) = 1
      my(ap = a); while (gcd(ap, d) != 1, ap += g); gam += pathinf(MS, ap, d); cnt++));
    w = MS[3]*gam~;     \\ in F coordinates
    w2 = (Tl - (l+1))*w;
    if (Bd*w2 != 0, error("not a cycle"));
    my(c = matsolve(H1~*H1, H1~*w2)); if (denominator(c) != 1, error("coords"));
    y = matsolve(TH - (l+1)*matid(#TH), c);
    listput(res, [d, cnt, y]));
  Vec(res);
}
Clattice(cc, n) = { my(L = matid(n)); for (i = 1, #cc, L = concat(L, cc[i][3])); my(d = denominator(L)); mathnf(L*d)/d; }
Klattice(D) = {
  my(H1 = D[2], n = #H1, M, S, U, V, Dg, L, ls = D[4]);
  M = D[3] - matid(n);
  for (i = 1, #ls, M = concat(M~, (restrictop(H1, D[5][i]) - (ls[i]+1)*matid(n))~)~);
  \\ lattice {x in Q^n : M x in Z^k}
  S = matsnf(M, 1); U = S[1]; V = S[2]; Dg = S[3];
  \\ U*M*V = Dg (k x n with diagonal in last rows?)
  L = matrix(n, n);
  my(dd = vector(n));
  \\ find diagonal entries: Dg is k x n; PARI puts the square diagonal block at the bottom
  my(k = #Dg~ ); \\ rows
  for (j = 1, n, dd[j] = Dg[k - n + j, j]; if (dd[j] == 0, error("not full rank")));
  for (j = 1, n, L[, j] = V[, j] / dd[j]);
  my(dn = denominator(L)); mathnf(concat(L, matid(n))*dn)/dn;
}
\\ 2-primary part of a lattice L (containing Z^n): L2 = L ∩ Z[1/2]^n
two_part(L) = { my(S = grp(L), e = if (#S, lcm(S), 1), odd = e/2^valuation(e, 2)); latsum(L*odd, matid(#L)); }
