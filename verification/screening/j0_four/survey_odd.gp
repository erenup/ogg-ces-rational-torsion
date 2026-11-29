default(parisizemax, 4000000000);
read("ms.gp"); read("cusp2.gp"); read("eta.gp");
sublat(A, B) = denominator(matsolve(B, A)) == 1;   \\ A subset B
v2ord(L) = { my(S = grp(L)); sum(i = 1, #S, valuation(S[i], 2)); }
survey1(N, nl) = {
  my(t0 = getwalltime(), D, H1, n, cc, CL, KL, C2, K2, pcs = List(), mv = 10^9, etac);
  D = setup(N, nl); H1 = D[2]; n = #H1;
  if (n == 0, print("N=", N, " genus 0"); return);
  cc = cuspclasses(D); CL = Clattice(cc, n); KL = Klattice(D);
  C2 = two_part(CL); K2 = two_part(KL);
  for (i = 1, #D[4], my(l = D[4][i], T = restrictop(H1, D[5][i]), dt = matdet((l+1)*matid(n) - T), s = sqrtint(dt));
     if (s^2 != dt, error("det not square")); listput(pcs, valuation(s, 2)); mv = min(mv, valuation(s, 2)));
  etac = etaC(N);
  print("N=", N, " g=", n/2, " C=", grp(CL), " Ceta=", etac, " C2=", grp2(C2), " K2=", grp2(K2),
        " C2<=K2:", sublat(C2, K2), " K2==C2:", K2 == C2, " v2|C2|=", v2ord(C2), " v2|K2|=", v2ord(K2), " min_l v2#J(F_l)=", mv,
        " v2#J(F_l) l=", D[4], ":", Vec(pcs), " t=", (getwalltime()-t0)\1000, "s");
}
