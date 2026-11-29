# The 2-primary rational torsion of J_0(r^a), r an odd prime, and Ogg's conjecture for odd prime-power levels

## 0. Results

Throughout p = 2, r is an odd prime, a >= 0, N = r^a (in Sections 2 and 4, N is any odd integer where stated).
z is the variable on H, q = e^{2 pi i z}.

- F_0(N): the function field of X_0(N) over Q. U(N): rational modular units.
- A(N): the group of F in F_0(N)^x with 2 | ord_z(F) for every z in H.
- A'(N): the group of F in F_0(N)^x whose divisor on Y_0(N) is 2 times a divisor.
- C(N): classes of rational cuspidal divisors of degree 0; C_N(Q): rational points of the cuspidal subgroup.

**Theorem G.** For every odd prime r and every a >= 0:

    A(r^a) = Q^x * U(r^a) * (j - 1728)^Z * F_0(r^a)^{x 2}        and        A'(r^a) = Q^x * U(r^a) * F_0(r^a)^{x 2}.

**Corollary G1.** For every odd prime r, every a >= 1 and every k >= 1, a function in F_0(r^a)^x whose divisor on
Y_0(r^a) is divisible by 2^k lies in Q^x U(r^a) F_0(r^a)^{x 2^k}; and

    J_0(r^a)(Q)_tors[2^infty] = C_{r^a}(Q)[2^infty] = C(r^a)[2^infty],

and C(r^a) is 2-saturated in J_0(r^a)(Q).

**Corollary G2 (Ogg's conjecture for odd prime-power levels).** For every odd prime r and every a >= 1:

    J_0(r^a)(Q)_tors = C_{r^a}(Q) = C(r^a).

Inputs. Theorem G uses: the unbounded-denominators theorem [CDT] (through [SELF_CONTAINED_SOURCE, Lemma 3.1]); Mazur's theorem
J_0(r)(Q)_tors = C(r) [Maz, Thm 1] at the prime level r (only its 2-primary part); Ogg's theorem that the
class of (0) - (infty) has order num((r-1)/12) in J_0(r) [Ogg] (in Lemma 3.1(d), for r = 1 mod 8); the
transformation formula of eta quotients [Ono, Thm 1.64] (in Lemma 3.1(d), to see that v_r is a congruence
function); the Eichler-Shimura relation, also at the prime 2; and, for the Hecke relation at 2 (Lemma H2),
three standard facts on abelian schemes over Z_2 listed in §4. Corollary G2 combines Corollary G1 with
[SELF_CONTAINED_SOURCE, Corollary B] (primes p >= 5, including p = r) and, for p = 3, with [Yoo2, Thm 1.4] (r != 3) and
[THREE_PRIMARY_SOURCE, Theorem 3] (r = 3). No statement of this file depends on proofs/THREE_BRANCH_D.md.

Relation to known results. For a = 1 this is Mazur's theorem (and is used). Let a >= 2.
- The equality C_{r^a}(Q) = C(r^a) was known: Guo-Yang-Yoo-Yu [GYYY] for a = 2 and Yoo-Yu [YY] for all a; the
  structure of C(N) is determined in [Yoo3]. So the new content of Corollary G1 is the equality of these
  groups with J_0(r^a)(Q)_tors[2^infty].
- The p-primary part of J_0(r^a)(Q)_tors for odd p != r was known: Lorenzini [Lor, Th. 4.6] for r >= 5 not
  congruent to 11 mod 12; Ling [Ling, Th. 4] for p not dividing 6r (and for p = 3 if r >= 5 and a = 2); Yoo
  [Yoo2, Thm 1.4 and remark (a) after it] for every odd p != r. (The first two as recalled in [Yoo2, §1].)
- The r-primary part (r >= 5) and the 3-primary part for r = 3 are in [SELF_CONTAINED_SOURCE] and [THREE_PRIMARY_SOURCE].
- The 2-primary part was not known for any infinite family of levels r^a with a >= 2. It was known at the
  levels where the whole group J_0(r^a)(Q)_tors had been computed: 27 and 49 (Ligozat), 125 (Poulakis), 81
  (Ozman-Siksek); see [Yoo2, §1, (6)]. The curves of levels 9 and 25 have genus 0.

The method does not extend to levels divisible by two different odd primes, nor to even levels; see §6.

[SELF_CONTAINED_SOURCE] = proofs/SELF_CONTAINED_PROOF.md (accepted source sha256 e3d8c6cff2134093f651c947c0ecd5fa5479fababd8ddc3b0a47499bd24893d4; public copy hash in `verification/README.md`).
[THREE_PRIMARY_SOURCE] = proofs/THREE_PRIMARY_PROOF.md (accepted source sha256 1432a68f76b519070b7d5f92db62ea8255fe30f46f50332dacb432cd41bef2d2; public copy hash in `verification/README.md`); it is used
only in Corollary G2.

## 1. Inputs from [SELF_CONTAINED_SOURCE], with p = 2

The following parts of [SELF_CONTAINED_SOURCE] are stated there for a prime p >= 5, but their proofs do not use this, or use it
only where indicated; we use them with p = 2.

- §1.1, §1.2: conventions (L_m, the left action, (1.1), (S1), (S2), lc), (K), (CDT), (W), (ES), (Lig).
- Lemma 2.1 (unit part up_l), Lemma 2.2 (a), (b), (d).
- §2.2: for F in A(N), pat(F) = (e_n mod 2)_n, where up_2(F) = prod (1 - q^n)^{e_n}, e_n in Z_2. pat(F) = 0 if
  and only if up_2(F) is a square in 1 + qZ_2[[q]]. Operators (B_r e)_n = e_{n/r},
  (U_r e)_n = r e_{nr} + [r does not divide n] e_n.
- Lemma 2.3 (a), (b), (c) and Corollary 2.4 (for a prime r != 2 and m = 1: F^b = F/F^(r) satisfies
  pat(F^b) = (1 - B_r U_r) pat(F) and U_r pat(F^b) = 0).
- Lemma 3.1, case r = 1: if g in A(N) and up_2(g) is a square in 1 + qZ_2[[q]], then g = G^2 with G a modular
  function for a congruence subgroup, meromorphic at the cusps, with algebraic Fourier coefficients. (The proof
  uses p >= 5 only through [SELF_CONTAINED_SOURCE, Lemma 2.2(c)], which is replaced by Lemma 2.1 below; for l != 2 the square
  root of V_l is given by the binomial series, for l = 2 by the hypothesis. The form Phi to which (CDT) is
  applied there is holomorphic on H and meromorphic at the cusps, which is the form of (CDT) quoted in
  [SELF_CONTAINED_SOURCE, §1.2]; if one prefers a form that is holomorphic at all cusps, one multiplies Phi by a power of
  Delta, which has integral coefficients and vanishes at every cusp.)
- Lemma H for an odd prime l not dividing N: if F in F_0(N)^x has div(F) = 2D + E with D a divisor on Y_0(N)
  and E cuspidal, both over Q, then pat(F)_{nl} = pat(F)_n for all n. (The proof of [SELF_CONTAINED_SOURCE, Lemma H] applies:
  the point T_l[D_0] - (l+1)[D_0] has 2-power order and reduces to 0 modulo l, and reduction modulo an odd
  prime l is injective on torsion; the relation e_{n/l} + l e_{nl} + [l does not divide n] e_n = (l+1) e_n
  in F_2 gives e_{nl} = e_n by induction on ord_l(n), l being a unit modulo 2.)

## 2. Elliptic points of order 2 and the function j - 1728

Let N be odd. For z in H let e_z be the order of the stabiliser of z in Gamma_0(N)/{±1}; ord_z(F) = e_z ord_x(F).
So F is in A(N) if and only if ord_x(F) is even at every point x of Y_0(N) that is not elliptic of order 2
(at elliptic points of order 3, e_z = 3 and ord_x(F) must be even). The elliptic points of order 2 lie over
j = 1728. They correspond to the solutions x mod N of x^2 = -1: the point z_x = (x + i)/N is fixed by
(x, -(x^2+1)/N; N, -x). For N = r^a, a >= 1, there are 2 of them if r = 1 mod 4 and none if r = 3 mod 4.

**Lemma 2.1.** Let l be a prime and F in A(N). In the decomposition F = c q^b (P_1/P_2) V of [SELF_CONTAINED_SOURCE, Lemma 2.1]
over Z_l, the polynomials P_1 and P_2 are squares of distinguished polynomials in Z_l[q].

*Proof.* As in [SELF_CONTAINED_SOURCE, Lemma 2.2(c)]: a root beta of P_1 P_2 in the punctured unit disc of C_l gives a point
x_beta of Y_0(N)(C_l) with j(x_beta) = j(beta) and multiplicity ± ord_{x_beta}(F). Since |j(beta)| = |beta|^{-1} > 1
and 1728 is an integer, j(x_beta) != 1728; so x_beta is not elliptic of order 2 and the multiplicity is even. □

**Lemma 2.2.** (a) j - 1728 lies in A(N); its order is 1 at every elliptic point of order 2; and
up_2(j - 1728) is a square, so pat(j - 1728) = 0.
(b) Let N = r^a. If F is in A(N), the orders of F at the elliptic points of order 2 are equal. Hence
A(N) = A'(N) * (j - 1728)^Z if r = 1 mod 4 and a >= 1, and A(N) = A'(N) if r = 3 mod 4.

*Proof.* (a) j - 1728 = E_6^2/Delta has a zero of order 2 at the points of SL_2(Z) i and no other zero on H;
at an elliptic point of order 2 its order is 2/2 = 1. Moreover
j - 1728 = q^{-1} (E_6(q)/prod (1-q^n)^{12})^2 with E_6 in 1 + qZ[[q]].
(b) Complex conjugation acts on H by z -> -conj(z), and F(-conj(z)) = conj(F(z)) because F has real Fourier
coefficients. It maps z_x to z_{-x}, and for N = r^a the two elliptic points of order 2 are z_x, z_{-x}. □

## 3. Squares of congruence functions (the kernel lemma)

Let T = (1 1; 0 1), S = (0 -1; 1 0), and

    gamma_3 = E_6/eta^{12}   (gamma_3^2 = j - 1728),      v_r(z) = (eta(z)/eta(rz))^3,      u_r = v_r^2,      w_r = (eta(z)/eta(rz))^{12}.

By (Lig), w_r is in U(r) for every odd prime r (sums ∓12(r - 1); r^{-12} is a square), and u_r is in U(r) if
r = 1 mod 4 (sums ∓6(r - 1), divisible by 24). gamma_3 and (eta(z)/eta(rz))^6 have rational Fourier
coefficients in q^{1/2}; v_r has rational coefficients in q^{1/8}.

**Lemma 3.1.** (a) Hom(SL_2(Z), mu_2) has order 2. Its non-trivial element sgn is trivial on Gamma(2), and
sgn(T) = sgn(S) = -1, sgn(-1) = 1. The function gamma_3 satisfies gamma_3∘gamma = sgn(gamma) gamma_3.
(b) Let N = r^a, a >= 1, and m a multiple of 2N. Every homomorphism theta: Gamma_0(N) -> mu_2 that is trivial
on Gamma(m) and on -1 is of the form theta(gamma) = sgn(gamma)^eps chi_r(d)^delta, where chi_r is the quadratic character
modulo r, gamma = (a b; c d), eps, delta in {0, 1}; and delta = 0 if r = 3 mod 4.
(c) Let r = 3 mod 4. The function (eta(z)/eta(rz))^6 satisfies f∘gamma = sgn(gamma) f for gamma in Gamma_0(r).
(d) Let r = 1 mod 4. The function v_r satisfies v_r∘gamma = theta_r(gamma) v_r for gamma in Gamma_0(r), with
theta_r a homomorphism to mu_2, theta_r = sgn^{eps_r} chi_r, where eps_r = 0 if r = 1 mod 8 and eps_r = 1 if
r = 5 mod 8.

*Proof.* (a) SL_2(Z) is generated by S and T with S^2 = (ST)^3 = -1. A homomorphism theta to mu_2 satisfies
theta(-1) = theta(S)^2 = 1 and theta(ST) = theta(ST)^3 = theta(-1) = 1; so theta(T) = theta(S), and there are
at most two. Reduction modulo 2 followed by the sign of SL_2(F_2) = S_3 is a non-trivial one, trivial on
Gamma(2); S and T map to transpositions. gamma_3 has no poles on H and gamma_3^2 = j - 1728 is invariant; so
gamma_3∘gamma = theta(gamma) gamma_3 with theta a homomorphism to mu_2, and theta(T) = -1 because
gamma_3 = q^{-1/2}(1 + ...).

(b) theta factors through the image of Gamma_0(N) in SL_2(Z/m). By the Chinese remainder theorem SL_2(Z/m) is
the product of the groups SL_2(Z/l^e) over the prime powers l^e exactly dividing m, and the reduction map
SL_2(Z) -> SL_2(Z/m) is surjective. So the image of Gamma_0(N) is the product of the groups G_l (l | m prime),
where G_l = SL_2(Z/l^e) for l != r, and G_r is the group of the matrices in SL_2(Z/r^e) whose lower left entry
is divisible by r^a (note that r^a | r^e, because N | m). Hence theta is a product of homomorphisms
theta_l: G_l -> mu_2.
- l = 2: G_2 = SL_2(Z/2^e) is a quotient of SL_2(Z); by (a), theta_2 is sgn^eps.
- l = r: the kernel of G_r -> (Z/r)^x, gamma -> d mod r, is an r-group, and r is odd; so
  theta_r(gamma) = chi(d mod r) with chi^2 = 1, that is chi = chi_r^delta.
- l odd, l != r: G_l = SL_2(Z/l^e) is a quotient of SL_2(Z), and a homomorphism to mu_2 of SL_2(Z) that is
  trivial on Gamma(l^e) is trivial (sgn is not trivial on Gamma(l^e), which maps onto SL_2(F_2)).
Finally theta(-1) = 1, sgn(-1) = 1 and chi_r(-1) = (-1)^{(r-1)/2}; so delta = 0 if r = 3 mod 4. (Characters of
functions are trivial on -1, because -1 acts trivially on H.)

(c) f = (eta(z)/eta(rz))^6 has no zeros or poles on H and f^2 = w_r is Gamma_0(r)-invariant; so
f∘gamma = theta(gamma) f with theta a homomorphism Gamma_0(r) -> mu_2. It is trivial on Gamma(4r). Indeed,
eta^6 is a modular form of weight 3 for SL_2(Z) with a character nu_6, that is,
eta(gamma z)^6 = nu_6(gamma) (cz + d)^3 eta(z)^6 (the quotient of the two sides is a holomorphic function on H
whose fourth power is 1, because eta^24 = Delta), and nu_6(T) = i. A character of SL_2(Z) is determined by its
value at T: in the abelianisation the relation S^2 = (ST)^3 gives S = T^{-3}. The group SL_2(Z/4) has a
character with value i at T (its abelianisation is cyclic of order 4, generated by the class of T: checker,
part K1). So nu_6 factors through SL_2(Z/4) and is trivial on Gamma(4). For gamma = (a b; c d) in Gamma_0(r)
put gamma' = (a, rb; c/r, d) in SL_2(Z); then r gamma(z) = gamma'(rz), so
f∘gamma = nu_6(gamma) nu_6(gamma')^{-1} f (the factors (cz + d)^3 cancel). If gamma is in Gamma(4r), then
gamma and gamma' are in Gamma(4), and theta(gamma) = 1. By (b), applied with m = 4r, theta = sgn^eps. From
f = q^{(1-r)/4}(1 + ...) and (1 - r)/4 in 1/2 + Z: theta(T) = -1; so eps = 1.

(d) v_r has no zeros or poles on H and v_r^2 = u_r is Gamma_0(r)-invariant; so theta_r is a homomorphism to
mu_2. It is trivial on a congruence subgroup: the eta quotient v_r(8z) = (eta(8z)/eta(8rz))^3 has weight 0,
and at the level 64r the sums sum delta r_delta = 24(1 - r) and sum (64r/delta) r_delta = 24(r - 1) are
divisible by 24; so by [Ono, Thm 1.64] (Newman; see (Lig)), v_r(8 gamma z) = (s/d) v_r(8z) for
gamma = (a b; c d) in Gamma_0(64r), where s = 8^3 (8r)^{-3} = r^{-3}, and (s/d) = (r/d) = chi_r(d) by
quadratic reciprocity (r = 1 mod 4); this is 1 if d = 1 mod r. So v_r(8z) is invariant under Gamma(64r), and
v_r is invariant under Gamma(512r): if gamma = (a b; c d) is in Gamma(512r), then gamma(z)/8 = gamma''(z/8)
with gamma'' = (a, b/8; 8c, d) in Gamma(64r). (The checker, part K2, verifies the statements on nu_6 and on
v_r(8z) on samples.) By (b), applied with m = 512r, theta_r = sgn^eps chi_r^delta. From
v_r = q^{(1-r)/8}(1 + ...): theta_r(T) = e^{2 pi i (1-r)/8}, which is 1 if r = 1 mod 8 and -1 if r = 5 mod 8;
as chi_r(T) = 1 this gives eps = eps_r. If delta were 0, then v_r (for r = 1 mod 8), respectively
v_r/gamma_3 (for r = 5 mod 8), would be Gamma_0(r)-invariant with rational coefficients, hence in F_0(r). In
the first case u_r = v_r^2 would be a square in F_0(r); but ord_infty(u_r) = (1 - r)/4 would then be twice
the order of v_r, and the divisor of v_r would be ((r-1)/8)((0) - (infty)), so (r-1)/8 would be a multiple
of the order n_r = (r - 1)/gcd(r - 1, 12) of the class of (0) - (infty) in J_0(r) ([Ogg]); this is false, since
(r-1)/8 < n_r unless gcd(r-1, 12) = 12, in which case (r-1)/8 = (3/2) n_r is not a multiple of n_r.
In the second case u_r/(j - 1728) would be a square in F_0(r); but its order at an elliptic point of order 2
(there are two, as r = 1 mod 4) is -1. So delta = 1. □

**Lemma K2 (kernel lemma).** Let N = r^a, a >= 0. Let F in F_0(N)^x and suppose that F = G^2, where G is a
modular function for some Gamma(m_1), meromorphic at the cusps, with algebraic Fourier coefficients. Then

    F = c * u * (j - 1728)^k * h^2      with c in Q^x, h in F_0(N)^x, k in {0, 1}, u in {1, u_r} (u = 1 unless r = 1 mod 4, a >= 1).

In particular F is in Q^x U(N) (j - 1728)^Z F_0(N)^{x 2}. If r = 3 mod 4 and a >= 1, then also
j - 1728 = c' w_r h'^2 with c' in Q^x and h' in F_0(r)^x; so in this case F is in Q^x U(N) F_0(N)^{x 2}.

*Proof.* Let m be a common multiple of m_1 and 2N. The function gamma_3 is invariant under Gamma(2) (Lemma
3.1(a)); and if r = 1 mod 4 and a >= 1, the function v_r is invariant under Gamma(2r) (Lemma 3.1(d): sgn is
trivial on Gamma(2), and chi_r(d) = 1 for d = 1 mod r). The function v_r is used only in this case. So G,
gamma_3 and (in this case) v_r are in L = L_m. For gamma in Gamma_0(N), (G∘gamma)^2 = F = G^2; so
G∘gamma = theta(gamma) G with theta a homomorphism Gamma_0(N) -> mu_2, trivial on Gamma(m) and on -1. If
a = 0, theta = sgn^eps with eps in {0, 1}, by Lemma 3.1(a); if a >= 1, theta = sgn^eps chi_r^delta by Lemma
3.1(b), with delta = 0 if r = 3 mod 4. Choose k, u and G_0 as follows. If a = 0 or r = 3 mod 4, then
theta = sgn^eps; put u = 1, k = eps and G_0 = gamma_3^eps. If r = 1 mod 4 and a >= 1, put u = u_r^delta,
k = eps + delta eps_r modulo 2 (k in {0, 1}) and G_0 = v_r^delta gamma_3^k. By Lemma
3.1, G_0 has the character theta on Gamma_0(N) (for a >= 1 note Gamma_0(N) ⊆ Gamma_0(r)), G_0 is in L, and
G_0^2 = u (j - 1728)^k. So k_0 = G/G_0 is invariant under Gamma_0(N); it lies in Qbar F_0(N) by (S2), and
k_0^2 = F/(u (j - 1728)^k) has rational coefficients. Put h = k_0/lc(k_0); then h^2 = k_0^2/lc(k_0^2) has
rational coefficients and lc(h) = 1; for tau in G_Q, tau(h) = ± h and lc(tau h) = 1, so tau(h) = h, and h is
in F_0(N) by (S2). Hence F = lc(k_0^2) u (j - 1728)^k h^2.
For the last statement: if r = 3 mod 4 and a >= 1, f = (eta(z)/eta(rz))^6 and gamma_3 have the same character
sgn on Gamma_0(r) (Lemma 3.1(a), (c)) and rational coefficients in q^{1/2}; so gamma_3/f is in Qbar F_0(r), and
the same argument gives j - 1728 = c' w_r h'^2. □

## 4. The Hecke relation

**Lemma H (odd l).** Let N be odd, l an odd prime not dividing N, and F in A'(N) * (j - 1728)^Z. Then
pat(F)_{nl} = pat(F)_n for all n >= 1.

*Proof.* pat(j - 1728) = 0 (Lemma 2.2(a)); so we may assume F in A'(N), and [SELF_CONTAINED_SOURCE, Lemma H] applies (§1). □

For the prime 2 we use three standard facts. Let N be odd, X the smooth proper model of X_0(N) over Z_2
([DR], [KM]); its fibres are geometrically connected, the cusp infinity is a section, and the completion of X
along this section is Spf Z_2[[q]], compatibly with q-expansions. Let J = Pic^0_{X/Z_2}, an abelian scheme.

- (ES2) Eichler-Shimura at 2: T_2 = Frob + Ver on J over F_2; hence T_2 acts on J(F_2) as 1 + 2 = 3
  ([Shi, §7.4], [DS, §8.7]).
- (FG) If Q in J(Q_2) is a torsion point that reduces to 0 in J(F_2), then 2Q = 0 (the kernel of reduction is
  the group of points of a formal group over Z_2, whose torsion is killed by 2: [Sil, IV.3.2(b), IV.6.1] for the
  one-dimensional case, [Katz, Appendix] in general). If moreover Q != 0, let G be the scheme-theoretic closure
  in J[2] of the subgroup {0, Q} of the generic fibre of J[2]. The group scheme J[2] is finite and flat over
  Z_2, and G is a closed subgroup scheme of J[2], finite and flat of order 2 over Z_2 ([Ray, §2.1]: the closure
  of a closed subscheme of the generic fibre is flat over Z_2, and the closure of a product is the product of
  the closures, so the group law of J[2] preserves G). G is not etale over Z_2: otherwise its two sections 0
  and Q would be disjoint, but they have the same reduction. By [OT] the group schemes of order 2 over Z_2
  are, up to isomorphism, Z/2 and mu_2 (they are the G_{a,b} with ab = 2, up to units). So G is isomorphic to
  mu_2.
- (DU) If G ⊆ J is a closed subgroup scheme isomorphic to mu_2, generated by Q = [D] with 2D = div(kappa),
  kappa in Q_2(X)^x, then for a suitable constant c_0 in Q_2^x the normalisation of X in Q_2(X)(sqrt(c_0 kappa))
  is finite etale over X. This follows from three standard facts.
  (i) Duality of isogenies. The quotient phi: J -> J' = J/G is an isogeny of abelian schemes over Z_2 with
  kernel G, and the dual isogeny phi^: J'^ -> J^ has kernel the Cartier dual of G ([Oda, §1, Theorem 1.1 and
  Corollary 1.3]; over a field [Mum, §15, Theorem 1]). The Cartier dual of mu_2 is the constant group Z/2. So
  phi^ is finite etale of degree 2. (It suffices to know this on the special fibre: a finite flat group
  scheme over Z_2 with etale special fibre is etale.)
  (ii) Let lambda: J -> J^ be the canonical principal polarisation and alpha: X -> J the map
  x -> [(x) - (infty)] (infty is a section of X over Z_2). The pull-back of phi^ along lambda∘alpha is a
  finite etale cover Y -> X of degree 2.
  (iii) The generic fibre of Y. Over Q_2, phi^ is the quotient of J'^ by the constant group Z/2. The line
  bundle of order 2 on J^ that becomes trivial on J'^ is the non-zero element of the kernel of (phi^)^* on
  Pic^0(J^) = J; this kernel is the kernel of the dual of phi^, which is phi; so the line bundle is the point
  Q. The map lambda^*: Pic^0(J^) = J -> Pic^0(J) = J^ is lambda (a polarisation is symmetric), and
  alpha^*: Pic^0(J) = J^ -> Pic^0(X) = J is -lambda^{-1} ([Mil, Lemma 6.9]). Hence the line bundle of order 2
  on X_{Q_2} that becomes trivial on Y_{Q_2} is (lambda∘alpha)^* Q = -Q = Q, the class of D. The etale double
  cover of X_{Q_2} with function field Q_2(X)(sqrt kappa) has the same line bundle, and two etale double
  covers of X_{Q_2} with the same line bundle of order 2 differ by a twist by an element of Q_2^x/Q_2^{x 2}
  (Kummer sequence on X_{Q_2}; H^0(X_{Q_2}, G_m) = Q_2^x because X_{Q_2} is proper and geometrically
  integral). So the function field of Y is Q_2(X)(sqrt(c_0 kappa)) for some c_0 in Q_2^x. Finally Y is etale
  over the regular scheme X, hence normal, and finite over X; so Y is the normalisation of X in this field.

**Lemma 4.1.** Let O be a discrete valuation ring with uniformiser 2 and fraction field K of characteristic 0,
and u in O^x. If the integral closure of O in K(sqrt u) is etale over O, then u = s^2 (1 + 4w) with s in O^x,
w in O.

*Proof.* If u is a square in K, it is the square of a unit. Otherwise the integral closure O' is finite etale
of rank 2 over O; so O' = O[t]/(t^2 + alpha t + beta) with separable reduction, which in characteristic 2
means that alpha is a unit. Replacing t by t/alpha (and beta by beta/alpha^2) we may assume alpha = 1, and
then K(sqrt u) = K(t) = K(sqrt(1 - 4 beta)).
So u = s^2 (1 - 4 beta) with s in K^x, and s is a unit because u and 1 - 4 beta are. □

**Lemma 4.2.** Let xi in Frac(Z_2[[q]])^x with decomposition xi = c q^b (pi_1/pi_2)^2 V ([SELF_CONTAINED_SOURCE, Lemma 2.1];
pi_1, pi_2 distinguished polynomials, V in 1 + qZ_2[[q]]), and suppose that xi = 1 + 4w with w in the
localisation O_q of Z_2[[q]] at the prime ideal (2). Then V is a square in 1 + qZ_2[[q]].

*Proof.* q is a unit of O_q. Write pi_i = q^{d_i} omega_i; then omega_i is in 1 + 2 O_q (the lower coefficients
of a distinguished polynomial are even), so omega_i^2 is in 1 + 4 O_q. Hence c q^{b'} V = xi (omega_2/omega_1)^2
is in 1 + 4 O_q, with b' = b + 2 d_1 - 2 d_2. The valuation of O_q restricted to Z_2((q)) is the minimum of the
valuations of the coefficients; so c is a 2-adic unit and c q^{b'} V - 1 has all coefficients divisible by 4.
This forces b' = 0, c = 1 mod 4 and V in 1 + 4qZ_2[[q]]. Finally (1 + 4W)^{1/2} = sum_k binom(1/2, k) 4^k W^k
has integral coefficients (binom(1/2, k) 4^k = (-1)^{k-1} 2 C_{k-1}, C_j the Catalan numbers) and converges
for W in qZ_2[[q]]. □

**Lemma H2 (the prime 2).** Let N be odd and F in A'(N) * (j - 1728)^Z. Then pat(F)_{2n} = pat(F)_n for all
n >= 1.

*Proof.* As pat(j - 1728) = 0 we may assume F in A'(N): div(F) = 2D + E, D a divisor on Y_0(N), E cuspidal,
both over Q. As in [SELF_CONTAINED_SOURCE, Lemma H, steps (1)-(3)]: P = [D - deg(D)(infty)] is a torsion point of J_0(N)(Q); we
may assume that it has 2-power order (replace F by an odd power); the function
T_2 F = F(2z) F(z/2) F((z+1)/2) lies in A(N), pat(T_2 F) = (B_2 + U_2) pat(F), div(T_2 F) = T_2(div F), and
T_2 E = 3E. So

    kappa := T_2 F / F^3   has   div(kappa) = 2 D',   D' = T_2 D - 3D,   [D'] = T_2 P - 3P =: Q.

Q is a torsion point of J_0(N)(Q), and by (ES2) it reduces to 0 modulo 2. We claim that up_2(kappa) is a
square. If Q = 0, then D' = div(h) with h in F_0(N)^x and kappa = c h^2. Let Q != 0. By (FG), 2Q = 0 and Q
generates a subgroup scheme mu_2 of J. By (DU), after multiplying kappa by a constant c_0 in Q_2^x, the field
Q_2(X)(sqrt kappa) is the function field of a finite etale double cover Y of X. Let O be the local ring of X
at the generic point eta of the special fibre: a discrete valuation ring with uniformiser 2. The integral
closure of O in Q_2(X)(sqrt kappa) is the semilocal ring of Y at the points above eta (Y is normal and finite
over X); so it is finite etale over O. The valuation of kappa is even (otherwise the extension is
ramified); dividing kappa by a power of 4 we may assume kappa in O^x, and by Lemma 4.1,
kappa = s^2 (1 + 4w), s in O^x, w in O. The q-expansion gives a local homomorphism O -> O_q (the local ring
of Spec Z_2[[q]] at the generic point of its special fibre). Put xi = kappa/s^2 = 1 + 4w in O_q. By Lemma 2.1
the polynomials in the decompositions of kappa and of s^2 are squares, so xi = c q^b (pi_1/pi_2)^2 V_xi, and
by Lemma 4.2, V_xi is a square. Hence up_2(kappa) = up_2(s)^2 V_xi is a square. This proves the claim.
So pat(kappa) = 0, and with e = pat(F): (B_2 + U_2) e = 3e = e in Pat. As (U_2 e)_n = 2 e_{2n} + [2 does not
divide n] e_n = [2 does not divide n] e_n, this reads e_{n/2} = e_n for all even n. □

## 5. Proof of Theorem G

**Lemma 5.1 (depleted functions).** Let a >= 2 and w in A(r^a) with U_r pat(w) = 0. Then w is in
Q^x U(r^a) (j - 1728)^Z F_0(r^a)^{x 2}.

*Proof.* Let f = pat(w). By Lemma 2.2(b), w is in A'(r^a) (j - 1728)^Z; by Lemma H and Lemma H2, f_{nl} = f_n for
every prime l != r (including l = 2). The relation (U_r f)_n = r f_{nr} + [r does not divide n] f_n = 0 in F_2
gives f_{nr} = f_n if r does not divide n, and f_{nr} = 0 if r | n. Hence f_n = f_1 [r^2 does not divide n].
Let u_0 = eta(z)/eta(r^2 z) if r >= 5, and u_0 = (eta(z)/eta(9z))^3 if r = 3. By (Lig), u_0 is in U(r^2) ⊆ U(r^a)
(the sums are ∓(r^2 - 1), divisible by 24 for r >= 5, and ∓24 for r = 3; r^{-2} and 3^{-6} are squares), and
its product exponents are odd exactly for the n not divisible by r^2; so pat(u_0)_n = [r^2 does not divide n].
Then g = w u_0^{-f_1} is in A(r^a) and pat(g) = 0. By [SELF_CONTAINED_SOURCE, Lemma 3.1, case r = 1] (§1), g = G^2 with G a
congruence function with algebraic coefficients, and Lemma K2 gives g in Q^x U(r^a) (j - 1728)^Z F_0(r^a)^{x 2}. □

*Proof of Theorem G.* First statement, by induction on a.
a = 0: an element y of Q(j)^x is c prod (j - a_i)^{n_i} over Qbar. The zeros of j - a_i on H have order 1 if
a_i != 0, 1728, order 3 if a_i = 0 and order 2 if a_i = 1728. So y is in A(1) if and only if n_i is even for
all a_i != 1728; then y is in Q^x (j - 1728)^Z Q(j)^{x 2} (conjugate a_i have equal exponents).
a = 1: let y in A(r). By Lemma 2.2(b), y = y' (j - 1728)^k with y' in A'(r): div(y') = 2D + E. The class
P = [D - deg(D)(infty)] in J_0(r)(Q) satisfies 2P in C(r), so it is a torsion point, and by Mazur's theorem
[Maz, Thm 1] P is in C(r): D - deg(D)(infty) = D_c + div(h) with D_c rational cuspidal, h in F_0(r)^x. Then
y'/h^2 has a cuspidal divisor, so y' is in Q^x U(r) F_0(r)^{x 2}. (For r = 3, 5, 7, 13 the curve has genus 0 and
no theorem is needed.)
a >= 2: let y in A(r^a). Put

    y_1(z) = prod_{j mod r} y((z + j)/r),        y^(r)(z) = prod_{j mod r} y(z + j/r) = y_1(rz),        y^b = y/y^(r).

y_1 is the norm of y(z/r) from Gamma_0(r^{a-1}) ∩ Gamma^0(r) to Gamma_0(r^{a-1}) (index r, coset representatives
T^j, because r | r^{a-1}; [SELF_CONTAINED_SOURCE, Lemma D, Step 0]); it has rational coefficients and its orders on H are sums
of orders of y; so y_1 is in A(r^{a-1}). By [SELF_CONTAINED_SOURCE, Corollary 2.4] (m = 1), y^b is in A(r^a) and
U_r pat(y^b) = 0. So y = y^b * y_1(rz), where:
- y^b is in Q^x U(r^a) (j - 1728)^Z F_0(r^a)^{x 2} by Lemma 5.1;
- y_1 is in Q^x U(r^{a-1}) (j - 1728)^Z F_0(r^{a-1})^{x 2} by induction, so y_1(rz) is in
  Q^x U(r^a) (j(rz) - 1728)^Z F_0(r^a)^{x 2}; and j(rz) - 1728 = gamma_3(rz)^2 is the square of a congruence
  function with rational coefficients, so it is in Q^x U(r^a) (j - 1728)^Z F_0(r^a)^{x 2} by Lemma K2.
This proves the first statement. For the second:
- a = 0: an element of Q(j)^x has a divisor on Y(1) divisible by 2 if and only if it is in Q^x Q(j)^{x 2}.
- a >= 1 and r = 3 mod 4: A'(r^a) = A(r^a) (Lemma 2.2(b)), and j - 1728 is in Q^x U(r^a) F_0(r^a)^{x 2} by the
  last statement of Lemma K2; so A'(r^a) = Q^x U(r^a) F_0(r^a)^{x 2}.
- a >= 1 and r = 1 mod 4: let F in A'(r^a), F = c u (j - 1728)^k h^2 with u in U(r^a). At an elliptic point of
  order 2 the order of F is even, that of u is 0, that of h^2 is even and that of j - 1728 is 1; so k is even. □

*Corollary G1.* As in [C, §8]: induction on k for the functions (if div(F) = 2^k D + E, then
F = c u G^{2^{k-1}} by the case k - 1, the divisor of G on Y_0(N) is 2D, so G = c' u' h^2); a point P of
J_0(N)(Q)[2^k] is [D] with 2^k D = div(F), F = c u h^{2^k}, and D - div(h) = div(u)/2^k is rational cuspidal.
Saturation: if 2D - E = div(F) with E rational cuspidal, F is in A'(N), F = c u h^2, and D - div(h) is
rational cuspidal. □

*Corollary G2.* For a = 1 this is Mazur's theorem [Maz, Thm 1]. Let a >= 2 and N = r^a. As
C(N) ⊆ C_N(Q) ⊆ J_0(N)(Q)_tors, it suffices to show J_0(N)(Q)_tors[p^infty] = C(N)[p^infty] for every prime p.
- p = 2: Corollary G1.
- p >= 5 (including p = r): [SELF_CONTAINED_SOURCE, Corollary B].
- p = 3 and r = 3: [THREE_PRIMARY_SOURCE, Theorem 3] (N = 3^a with a >= 2 lies in the family Fam of [THREE_PRIMARY_SOURCE], with M = 1).
- p = 3 and r != 3: [Yoo2, Thm 1.4], because 3 does not divide N (see also remark (a) after that theorem).
  The proof in [Yoo2, §6] is written, for p = 3, under the assumption that N has a prime divisor = 2 mod 3;
  this holds if r = 2 mod 3. If r = 1 mod 3, the statement is also Lorenzini's theorem [Lor, Th. 4.6] (it
  applies because r >= 5 and r is not congruent to 11 mod 12), and it is [C, Corollary C1] (N = r^a lies in
  the class Nc of [C]).
The case p = 3 is also contained in Corollary E of [D]; the proof above does not use [D]. □

## 6. Remarks

1. Why prime powers. The proof uses three things that are special. (i) For r^2 | N the twist-norm y^(r) is the
pull-back of the norm y_1 of level N/r; so no descent lemma is needed to lower the exponent from a to a - 1.
(ii) The last step, from level r to level 1, is Mazur's theorem. For p = 2 the norm descent of [C, Lemma N]
is not available at a prime r || N: the index r + 1 is even. (iii) There is one odd prime, so the elliptic
points of order 2 are conjugate and the depleted patterns are f_1 [r^2 does not divide n], realised by a
unit in F_0(r^2).
2. Levels with two odd primes. The same induction reduces a level N = r_1^{a_1} r_2^{a_2} (a_i >= 2) to
functions that are depleted at r_1 and live at level r_1^{w} r_2; there the prime r_2 divides the level once,
the Hecke relations leave a free parameter in the pattern (x_{k+2} = x_k + A + B for the pattern along the
powers of r_2), and neither a descent nor a base theorem is available. For even levels the prime 2 cannot be
depleted, and the descent at 2 has index 2 (if 4 | N).
3. Pattern-zero classes at general odd level. For odd N the homomorphisms Gamma_0(N) -> mu_2 that are trivial
on a congruence subgroup and on the elliptic elements of order 2 form a group of rank t (the number of prime
divisors of N), and each of them is the character of a rational function F_theta with pat(F_theta) = 0. The
conjecture predicts that each is the character of the square root of an eta quotient. For odd squarefree
N <= 3000 this is verified by a computation in exact arithmetic (exploration script `explore_p2_shimura.py` of the accepted source, an
exploration script without negative controls, which is not part of the checked material: the rank of
{eta quotients v with v^2 in F_0(N)} modulo {v in F_0(N)} is t at all 1213 levels). So no counterexample to
the conjecture arises from pattern-zero classes at these levels. This remark is not used in any proof.

## 7. Exact checks

the checker `verification/core/checkers/j0_two_prime_power/check_p2G.py` (Python standard library, exact arithmetic, fails closed, negative controls, identical
output under python3 -I and python3 -I -O): see its header. Command (in that directory): `python3 -I -O check_p2G.py 1400`.

Parts K1-K7 check the finite facts used in §3-§5: the numbers of homomorphisms to Z/2 of the finite groups in
Lemma 3.1(a), (b), and the abelianisation of SL_2(Z/4) used in Lemma 3.1(c); the characters of gamma_3,
(eta(z)/eta(rz))^6 and v_r, the triviality of nu_6 on Gamma(4) and the character of v_r(8z) on Gamma_0(64r), from
the transformation formula of eta on finitely many matrices; Ligozat's conditions and the patterns of the
units; the arithmetic of Lemma 3.1(d); the integrality of sqrt(1 + 4W); the patterns killed by U_r; the
elliptic points of order 2.

Part K8 is a consequence test that is independent of the proof. By theory

    C(N)[2^infty] ⊆ J_0(N)(Q)[2^infty] ⊆ K(N),

where K(N) is the group of the x in H_1(X_0(N), Z) ⊗ Q_2/Z_2 that are fixed by complex conjugation and satisfy
T_l x = (l+1) x for 8 odd primes l not dividing N (Eichler-Shimura, and the injectivity of reduction modulo l
on 2-power torsion). The checker computes the invariants of C(N)[2^infty] and of K(N).
- C(N) is computed from the eta quotients that satisfy Ligozat's four conditions. That this gives C(N) uses
  two facts: every rational modular unit is a constant times an eta quotient with integral exponents; and an
  eta quotient that is invariant under Gamma_0(N) satisfies the four conditions, including the condition that
  prod delta^{r_delta} is a square, which matters at the prime 2. Both are proved in Lemma 1.1 of
  proofs/MAIN_PROOF.md (the first also in [D, Remark 5.1]; the second follows from [Ono, Thm 1.64]).
- The two groups are compared by their orders and invariants, not as subgroups of one group. The checker fails
  if ord_2 #C(N) > ord_2 #K(N). If the orders are equal, the three groups above are equal, and Corollary G1 is
  proved at this level by the computation alone.
- Validation: at the 20 prime levels 11, ..., 257 of the test, K(N) equals the 2-part of Mazur's group.
- Result for the 19 odd prime powers r^a <= 1400 with a >= 2: equality at 18 levels (9, 25, 27, 49, 81, 121,
  125, 169, 243, 343, 361, 529, 625, 729, 841, 961, 1331, 1369). At N = 289 the group K(N) is larger than
  C(N)[2^infty] = (Z/4)^2 by a factor 2, and the test decides nothing; in this file Theorem G is the only
  argument at that level.
- Sign of complex conjugation: at all 37 levels of positive genus in this test, the kernel defined with
  iota x = -x has the same invariants as K(N). So K8 cannot detect a wrong sign convention for iota. The
  convention is that of the module `eisplus_elliptic.py`; the self-test of that module contains a
  control at N = 250, p = 5, where the kernels for the two signs differ.

Not covered by the checker: (CDT), the theorems of Mazur and Ogg, (ES2), (FG), (DU), Lemmas 4.1 and 4.2 beyond
the sample series, Lemma H2, Lemma K2 and the induction on actual functions. The group-theoretic facts are
checked for the listed moduli only, and the characters on finitely many matrices.

## 8. References

- [C] proofs/THREE_BRANCH_C.md (a pointer in the proof of Corollary G1 and in Remark 6.1, and an alternative source in
  the proof of Corollary G2). [D] proofs/THREE_BRANCH_D.md (mentioned in §7 and in the last sentence of the proof of
  Corollary G2). No proof in this file uses [C] or [D]. [SELF_CONTAINED_SOURCE], [THREE_PRIMARY_SOURCE]: see §0.
- [CDT] F. Calegari, V. Dimitrov, Y. Tang, The unbounded denominators conjecture, J. Amer. Math. Soc. 38 (2025).
- [DR] P. Deligne, M. Rapoport, Les schemas de modules de courbes elliptiques, LNM 349 (1973).
- [DS] F. Diamond, J. Shurman, A first course in modular forms, Springer, 2005.
- [GYYY] J.-W. Guo, Y. Yang, H. Yoo, M. Yu, The rational cuspidal subgroup of J_0(p^2 M) with M squarefree,
  arXiv:2109.00174.
- [Katz] N. Katz, Galois properties of torsion points on abelian varieties, Invent. Math. 62 (1981), Appendix.
- [KM] N. Katz, B. Mazur, Arithmetic moduli of elliptic curves, Princeton, 1985.
- [Ling] S. Ling, On the Q-rational cuspidal subgroup and the component group of J_0(p^r), Israel J. Math. 99
  (1997), 29-54.
- [Lor] D. Lorenzini, Torsion points on the modular Jacobian J_0(N), Compositio Math. 96 (1995), 149-172.
- [Maz] B. Mazur, Modular curves and the Eisenstein ideal, Publ. Math. IHES 47 (1977).
- [Mil] J. Milne, Jacobian varieties, in: Arithmetic Geometry (Cornell, Silverman eds.), Springer, 1986.
- [Mum] D. Mumford, Abelian varieties, Oxford University Press, 1970.
- [Oda] T. Oda, The first de Rham cohomology group and Dieudonne modules, Ann. Sci. ENS (4) 2 (1969), 63-135.
- [Ogg] A. Ogg, Rational points on certain elliptic modular curves, Proc. Sympos. Pure Math. 24, AMS, 1973,
  221-231. (The order of (0) - (infty) in J_0(r); it is also part of Mazur's theorem as quoted in [SELF_CONTAINED_SOURCE, (M)].)
- [Ono] K. Ono, The web of modularity, CBMS Regional Conference Series in Mathematics 102, AMS, 2004.
- [OT] F. Oort, J. Tate, Group schemes of prime order, Ann. Sci. ENS 3 (1970).
- [Ray] M. Raynaud, Schemas en groupes de type (p, ..., p), Bull. Soc. Math. France 102 (1974), 241-280.
- [Shi] G. Shimura, Introduction to the arithmetic theory of automorphic functions, Princeton, 1971.
- [Sil] J. Silverman, The arithmetic of elliptic curves, Springer, 1986.
- [Yoo2] H. Yoo, The rational torsion subgroup of J_0(N), Adv. Math. 426 (2023); arXiv:2106.01020.
- [Yoo3] H. Yoo, The rational cuspidal divisor class group of X_0(N), J. Number Theory 242 (2023), 278-401;
  arXiv:1908.06411.
- [YY] H. Yoo, M. Yu, The rational cuspidal subgroup of J_0(N), arXiv:2504.12564.

