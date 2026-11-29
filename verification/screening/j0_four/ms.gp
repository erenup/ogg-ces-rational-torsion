\\ Independent integral Manin-symbol code for X_0(N) (written for this review).
\\ H_1(X_0(N), cusps, Z) = (Z[P^1(Z/N)] / (x + xS, x + xT3 + xT3^2)) / torsion.
P1init(N) = {
  my(reps = List(), idx = matrix(N, N), u, c, d, k, units);
  units = [u | u <- [1..N], gcd(u, N) == 1];
  for (c = 0, N-1, for (d = 0, N-1,
    if (gcd(gcd(c, d), N) == 1 && idx[c+1, d+1] == 0,
      listput(reps, [c, d]); k = #reps;
      for (i = 1, #units, idx[(units[i]*c)%N + 1, (units[i]*d)%N + 1] = k))));
  [Vec(reps), idx];
}
P1ind(P, N, c, d) = P[2][(c % N) + 1, (d % N) + 1];
\\ cusp invariant for a/c (gcd(a,c)=1): [level d, (c/d)*a mod gcd(d,N/d)]
cuspinv(N, a, c) = {
  my(d = gcd(c, N), g, c0);
  if (c == 0, return([N, 0]));
  g = gcd(d, N/d); c0 = c/d;
  [d, if (g == 1, 0, lift(Mod(c0*a, g)))];
}
cusplist(N) = {
  my(L = List());
  fordiv(N, d, my(g = gcd(d, N/d)); for (a = 0, g-1, if (gcd(a, g) == 1 || g == 1, listput(L, [d, a]))));
  Vec(L);
}
liftSL2(N, c, d) = {
  \\ integers (a b; c' d') in SL2(Z) with (c',d') = (c,d) mod N
  my(cc = c, dd = d, t, a, b, v);
  if (cc == 0 && dd == 0, error("bad"));
  if (gcd(cc, dd) != 1,
    t = 0; while (gcd(cc, dd + t*N) != 1, t++); dd = dd + t*N);
  if (cc == 0, cc = N; if (gcd(cc,dd) != 1, error("lift")));
  v = gcdext(dd, cc);  \\ v[1]*dd + v[2]*cc = 1  => a*dd - b*cc = 1 with a = v[1], b = -v[2]
  [v[1], -v[2], cc, dd];
}
\\ Build the module
MSinit(N) = {
  my(P = P1init(N), n, rels = List(), x, y, z, S, T, i, v, Y, m, cl, ncl, bd, H1, R, sec);
  n = #P[1];
  for (i = 1, n,
    x = P[1][i];
    v = vector(n); v[i] += 1; v[P1ind(P, N, x[2], -x[1])] += 1; listput(rels, v);
    v = vector(n); v[i] += 1; y = [x[2], -x[1]-x[2]]; v[P1ind(P, N, y[1], y[2])] += 1;
    z = [y[2], -y[1]-y[2]]; v[P1ind(P, N, z[1], z[2])] += 1; listput(rels, v));
  R = matrix(n, #rels, i, j, rels[j][i]);   \\ n x (#rels): columns are relations
  \\ Y: rows form Z-basis of integer vectors orthogonal to all relations
  Y = matkerint(R~)~;     \\ rows: y with y*R = 0
  m = #Y~;
  \\ section: integer matrix Sec (n x m) with Y*Sec = Id
  my(hh = mathnf(Y, 1)); if (hh[1] != matid(m), error("Y not surjective"));
  sec = hh[2][, n-m+1..n];
  if (Y*sec != matid(m), error("no section"));
  \\ cusps and boundary
  cl = cusplist(N); ncl = #cl;
  bd = matrix(ncl, n);
  for (i = 1, n,
    x = P[1][i]; my(g = liftSL2(N, x[1], x[2]), ci, cj);
    \\ symbol {g0, g inf} = {b/d, a/c}; boundary [a/c] - [b/d]
    ci = cuspinv(N, g[1], g[3]); cj = cuspinv(N, g[2], g[4]);
    bd[vecsearch_cusp(cl, ci), i] += 1; bd[vecsearch_cusp(cl, cj), i] -= 1);
  [N, P, Y, sec, cl, bd, m];
}
vecsearch_cusp(cl, c) = { for (i = 1, #cl, if (cl[i] == c, return(i))); error(Str("cusp ", c)); }
\\ operator given on Manin symbols as function x -> vector in Z^n ; induced matrix on F = Z^m
indop(MS, f) = {
  my(N = MS[1], P = MS[2], Y = MS[3], sec = MS[4], n = #P[1], m = MS[7], A = matrix(n, n), w);
  for (i = 1, n, w = f(P[1][i]); A[, i] = w~);
  Y * A * sec;
}
heilbronn(l) = {
  my(L = List());
  for (a = 1, l, for (b = 0, a-1, for (d = 1, l, for (c = 0, d-1, if (a*d - b*c == l, listput(L, [a,b,c,d]))))));
  Vec(L);
}
heckeF(MS, l) = {
  my(N = MS[1], P = MS[2], n = #P[1], H = heilbronn(l));
  indop(MS, x -> my(v = vector(n)); for (k = 1, #H, my(h = H[k]); v[P1ind(P, N, x[1]*h[1] + x[2]*h[3], x[1]*h[2] + x[2]*h[4])] += 1); v);
}
iotaF(MS) = {
  my(N = MS[1], P = MS[2], n = #P[1]);
  indop(MS, x -> my(v = vector(n)); v[P1ind(P, N, -x[1], x[2])] = 1; v);
}
bdF(MS) = MS[6] * MS[4];   \\ boundary on F: bd * section
\\ path {inf, a/c} as Manin symbols (vector in Z^n), via continued fraction convergents
pathinf(MS, a, c) = {
  my(N = MS[1], P = MS[2], n = #P[1], v = vector(n), cf, qprev = 0, qcur = 1, k, qn, sgn);
  if (c == 0, return(v));
  cf = contfrac(a/c);
  \\ k = 0 term: (q_0 : -q_{-1}) = (1 : 0)
  v[P1ind(P, N, 1, 0)] += 1;
  qprev = 0; qcur = 1;   \\ q_{-1}, q_0
  for (k = 1, #cf - 1,
    qn = cf[k+1]*qcur + qprev;
    \\ symbol (q_k : (-1)^{k-1} q_{k-1})
    v[P1ind(P, N, qn, (-1)^(k-1)*qcur)] += 1;
    qprev = qcur; qcur = qn);
  v;
}
