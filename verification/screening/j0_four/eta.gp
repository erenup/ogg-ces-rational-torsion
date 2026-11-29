\\ C_eta(N): rational cuspidal divisor classes of degree 0 modulo divisors of eta quotients satisfying Ligozat
etaC(N) = {
  my(dv = divisors(N), k = #dv, A, K, Lam, ordm, nd, Dv, D0, Q);
  \\ Ligozat lattice: sum r = 0, sum d r = 0 (24), sum (N/d) r = 0 (24), prod d^r square
  my(fa = factor(N)[,1], np = #fa);
  A = matrix(3 + np, k + 2 + np);
  for (j = 1, k, A[1, j] = 1; A[2, j] = dv[j]; A[3, j] = N/dv[j];
    for (t = 1, np, A[3 + t, j] = valuation(dv[j], fa[t])));
  A[2, k+1] = -24; A[3, k+2] = -24; for (t = 1, np, A[3+t, k+2+t] = -2);
  K = matkerint(A); Lam = mathnf(K[1..k, ]);
  \\ order of eta(delta z) at a cusp of level d
  my(lev = dv, cnt = vector(k, i, eulerphi(gcd(dv[i], N/dv[i]))));
  ordm = matrix(k, k, i, j, my(d = lev[i], de = dv[j]); N*gcd(d, de)^2 / (24*gcd(d, N/d)*d*de));
  Dv = ordm * Lam;  \\ columns: divisors (coefficients n_d on orbit sums O_d)
  if (denominator(Dv) != 1, error("non-integral eta divisor"));
  \\ D^0 basis: integer vectors n with sum n_d cnt_d = 0
  D0 = matkerint(Mat(cnt));
  Q = matsolve(D0~*D0, D0~*Dv);  \\ coordinates of eta divisors in D0 basis
  if (denominator(Q) != 1, error("coords"));
  [x | x <- matsnf(Q), x != 1];
}
