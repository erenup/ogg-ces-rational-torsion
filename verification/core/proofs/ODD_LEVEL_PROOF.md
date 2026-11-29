# The 2-primary rational torsion of J_0(N) for every odd N

## 0. Results

Throughout p = 2 and N is an odd positive integer. z is the variable on H, q = e^{2 pi i z}.

- F_0(N): the function field of X_0(N) over Q. U(N): rational modular units.
- A(N): the F in F_0(N)^x with ord_z(F) even for every z in H.
- A'(N): the F in F_0(N)^x whose divisor on Y_0(N) is 2 times a divisor.
- E(N): the eta quotients v = prod_{delta | N} eta(delta z)^{c_delta} with c_delta in Z and sum c_delta = 0.
  E_3(N): the subgroup of the cubes v^3, v in E(N) (all exponents divisible by 3).
- C(N): classes of rational cuspidal divisors of degree 0; C_N(Q): rational points of the cuspidal subgroup.

**Theorem 1.** For every odd N:

    A(N) = Q^x * U(N) * (j - 1728)^Z * F_0(N)^{x 2}        and        A'(N) = Q^x * U(N) * F_0(N)^{x 2}.

**Corollary 2.** For every odd N and every k >= 1, a function in F_0(N)^x whose divisor on Y_0(N) is divisible by
2^k lies in Q^x U(N) F_0(N)^{x 2^k}; hence

    J_0(N)(Q)_tors[2^infty] = C_N(Q)[2^infty] = C(N)[2^infty],

and C(N) is 2-saturated in J_0(N)(Q).

**Corollary 3.** For every odd N: J_0(N)(Q)_tors = C_N(Q) = C(N) (the generalized Ogg conjecture at odd levels).
Here the odd part is [SELF_CONTAINED_SOURCE, Corollary B] (p >= 5) and [D, Corollary E] (p = 3). The p = 3 input
[D, Corollary E] uses Yoo's theorem; Yoo's proof uses Mazur–Ohta Eisenstein-ideal theory.

**Corollary 4 (Mordell–Weil statement; elliptic points of order 2).** Let N be odd and F a rational function on
X_0(N) all of whose orders on H are even. Then the orders of F at the elliptic points of order 2 of X_0(N)
have the same parity. Equivalently, if S is a non-empty proper Galois-stable subset of the set of elliptic points
of order 2, and

    x_S = [sum_{x in S} x - |S|(infinity)] in J_0(N)(Q),

then x_S is not in 2 J_0(N)(Q) + C(N). Equivalently, the divisor sum_{x in S} x does not lie in
2 Div(X_0(N))(Q) + (rational cuspidal divisors) + (principal divisors). For N = 65 see Remark 9.5.

For prime N, Theorem 1 contains the 2-primary part of Mazur's theorem. The proofs of Theorem 1 and Corollaries 2
and 4 below do not use Mazur's theorem. Corollary 3 has the Yoo/Mazur–Ohta dependence just noted. Corollary 4
is a statement on CM points of discriminant -4 (for N = 65 see §10).

Files quoted (read-only):
- [SELF_CONTAINED_SOURCE] proofs/SELF_CONTAINED_PROOF.md
  (p >= 5; conventions, unit parts, patterns, Lemma 3.1, Lemma D Step 0 and Step 5);
- [G] proofs/TWO_PRIMARY_PROOF.md
  (p = 2 at odd prime powers; we use Lemma 2.1, Lemma 3.1(a), Lemma H (odd l), Lemma H2, Corollary G1, and
  the proof of Theorem G in the cases a = 0 and a >= 2 only);
- [D] proofs/THREE_BRANCH_D.md (Remark 5.1 in §3 and Corollary E for Corollary 3 only);
Deep inputs: the unbounded-denominators theorem [CDT] (through Lemma T below) and the facts on abelian schemes
over Z_2 used in [G, Lemma H2]. New in this file: the descent along z -> rz at a prime r || N for p = 2
(Lemma D2), which rests on a vanishing statement in group cohomology (Lemma C), and the calculus of
functions with characters that makes it applicable (Sections 3, 4, 6).

## 1. Conventions

We use [SELF_CONTAINED_SOURCE, §1.1]: for m >= 1, F_m is the field of modular functions of level m with Fourier coefficients in
Q(zeta_m), L_m = Qbar F_m is the field of all modular functions of level m with algebraic Fourier
coefficients, SL_2(Z/m)/{±1} = Gal(L_m/Qbar(j)) acts on the left by q(f) = f∘gamma^{-1}, G_Q acts on the
coefficients of the expansion in q^{1/m}, and

    sigma q sigma^{-1} = alpha_d^{-1} q alpha_d,     alpha_d = diag(1, d),  d = eps(sigma) mod m.        (1.1)

lc(f) is the leading coefficient of f at infinity. L_infty is the union of the L_m, and L_Q is the subfield of
L_infty of functions whose expansion at infinity (in q^{1/m}) has rational coefficients. Elements of L_infty
are called congruence functions.

T = (1 1; 0 1), S = (0 -1; 1 0). gamma_3 = E_6/eta^12, so gamma_3^2 = j - 1728; gamma_3 has rational coefficients
in q^{1/2}, simple zeros at the points of SL_2(Z) i and no other zeros or poles on H.

**(BD) Bounded denominators.** Every f in L_m^x can be written f = Phi_1/Phi_2 with Phi_1, Phi_2 holomorphic
modular forms of the same weight for Gamma(m) whose expansions in q^{1/m} have coefficients in the ring of
integers O_K of a number field K. (Take Phi_2 = Delta^s P(j) with P a polynomial vanishing to high order at the
j-invariants of the poles of f and s large, so that Phi_1 = f Phi_2 is a cusp form with algebraic coefficients.
Then z -> Phi_1(mz) is a cusp form for Gamma_1(m^2), and its q-expansion is the expansion of Phi_1 in q^{1/m};
the space of cusp forms of a given weight for Gamma_1(m^2) has a basis with integral coefficients
[Shi, Thm 3.52], and Phi_1(mz) is a combination of this basis with algebraic coefficients; so a multiple of
Phi_1 has coefficients in O_K.) Consequently, for every prime l and every
place w of K above l, with O_w the completion: f lies in Frac(O_w[[q^{1/m}]]).

**Unit parts in fractional powers.** Let l be a prime, O_w as above, x = q^{1/m}. By [SELF_CONTAINED_SOURCE, Lemma 2.1] applied
with the variable x, every nonzero f in Frac(O_w[[x]]) is uniquely c x^b (P_1/P_2) V with P_i coprime
distinguished polynomials in x, P_i(0) != 0, and V in 1 + x O_w[[x]]; V =: up_w(f), and up_w is a homomorphism.
If f lies in Q_l((q)) (that is, the coefficients are in Q_l and only integral powers of q occur), then by
uniqueness (apply the automorphisms of O_w over Z_l and the substitutions x -> zeta x, zeta^m = 1) c is in
Q_l, P_i in Z_l[q], V in 1 + qZ_l[[q]], and this is the decomposition of [SELF_CONTAINED_SOURCE, Lemma 2.1] over Z_l in the
variable q.

**Lemma Z (squares have pattern zero).** Let h in L_infty^x have an expansion c q^b W(q) with c in Q^x, b in Q
and W in 1 + qQ[[q]]. If h = k^2 with k in L_infty, then W lies in Frac(Z_2[[q]]) and up_2(W) is a square in
1 + qZ_2[[q]].

*Proof.* Let k in L_m; we may take m even. By (BD), k is in Frac(O_w[[x]]) for a place w above 2, x = q^{1/m},
and so is h; hence W = h/(c q^b) is in Frac(O_w[[x]]), and by the remark above its decomposition has
P_i in Z_2[q] and V = up_2(W) in 1 + qZ_2[[q]]; in particular W is in Frac(Z_2[[q]]). As up_w is a homomorphism,
V = up_w(h) = X^2 with X = up_w(k) in 1 + xO_w[[x]]. The series X is the unique square root of V with constant
term 1 in the fraction field of O_w[[x]]; V has such a square root in 1 + qQ_2[[q]] (binomial series), so
X is in Q_2[[q]] ∩ O_w[[x]] = Z_2[[q]]. □

## 2. A vanishing statement in group cohomology

Let r be an odd prime, e >= 1, and m_0 an integer prime to r and divisible by 4. Put m = r^e m_0. Let M be a
divisor of m_0 (in this file M is odd). Let

    H    = the image of Gamma_0(M) in SL_2(Z/m_0)            (the matrices with c = 0 mod M),
    Q~   = SL_2(Z/r^e) x H,          Q~' = B x H,     B = { (a b; c d) in SL_2(Z/r^e) : b = 0 mod r },
    Q    = Q~/{±1},                  Q'  = Q~'/{±1}.

By the Chinese remainder theorem and the surjectivity of SL_2(Z) -> SL_2(Z/m), Q is the image of Gamma_0(M) in
SL_2(Z/m)/{±1} and Q' is the image of Gamma' = Gamma_0(M) ∩ Gamma^0(r). Let A = mu_{2^infty} (isomorphic to
Q_2/Z_2), with trivial action.

**Lemma C.** Assume that there is a homomorphism psi: H -> A with psi(-1) = -1. Then the restriction map

    H^2(Q, A) -> H^2(Q', A)

is injective.

*Proof.* (1) The group SL_2(Z/r^e). Let K_1 be the kernel of the reduction SL_2(Z/r^e) -> SL_2(F_r); it is an
r-group. (i) Hom(SL_2(Z/r^e), A) = 0: a homomorphism to a 2-group is trivial on K_1, and SL_2(F_r) has no
non-trivial homomorphism to a 2-group (it is perfect for r >= 5, and SL_2(F_3) has abelianisation Z/3).
(ii) H^2(SL_2(Z/r^e), A) = 0. Indeed H^i(K_1, A) = 0 for i > 0 (A is 2-primary and K_1 has odd order), so
H^2(SL_2(Z/r^e), A) = H^2(SL_2(F_r), A) by inflation. The restriction to a Sylow 2-subgroup S is injective on
cohomology with 2-primary coefficients. The only involution of SL_2(F_r) is -1 (an involution has eigenvalues
±1 and determinant 1), so S has a unique involution and is cyclic or generalized quaternion
[Gor, Thm 5.4.10(ii)]; for such S, H^2(S, Q/Z) = H^3(S, Z) = 0 [CE, Ch. XII, §7]. Hence H^2(SL_2(F_r), A) = 0.

(2) The subgroup N_r of Q. The map g -> class of (g, 1) is an injective homomorphism SL_2(Z/r^e) -> Q (because
-1 != 1 in H, as 4 | m_0); let N_r be its image. It is normal, and Q/N_r = H/{±1} =: Hbar. By (1) the terms
E_2^{0,1}, E_2^{1,1}, E_2^{0,2} of the Hochschild-Serre spectral sequence H^a(Hbar, H^b(N_r, A)) => H^{a+b}(Q, A)
vanish. Hence the inflation map H^2(Hbar, A) -> H^2(Q, A) is an isomorphism.

(3) The subgroup N'_r = N_r ∩ Q' is the image of B x 1, and Q'/N'_r = Hbar. The five-term exact sequence of
Q' -> Hbar reads

    H^1(Q', A) --res--> H^1(N'_r, A)^{Hbar} --> H^2(Hbar, A) --inf--> H^2(Q', A).

We show that res is surjective. Let phi be a homomorphism B -> A. If phi(-1) = 1, then (g, h) -> phi(g) is a
homomorphism Q~' -> A that is trivial on (-1, -1); so it defines an element of H^1(Q', A) restricting to phi.
If phi(-1) != 1, then phi(-1) = -1 (because (-1)^2 = 1), and (g, h) -> phi(g) psi(h) is trivial on (-1, -1) and
restricts to phi. Hence the inflation map H^2(Hbar, A) -> H^2(Q', A) is injective.

(4) Let xi in H^2(Q, A) restrict to 0 on Q'. By (2), xi is the inflation of some xibar in H^2(Hbar, A); its
restriction to Q' is the inflation of xibar from Hbar to Q', so xibar = 0 by (3). □

**Lemma 2.1 (the character psi_2).** There is a homomorphism psi_2: SL_2(Z) -> mu_4, trivial on Gamma(4), with
psi_2(T) = i and psi_2(-1) = -1. It generates Hom(SL_2(Z/2^f), A) for every f >= 2, and psi_2^2 = sgn, the
non-trivial homomorphism SL_2(Z) -> mu_2 (it is trivial on Gamma(2), and sgn(T) = sgn(S) = -1). Moreover
psi_2(alpha_d^{-1} gamma alpha_d) = psi_2(gamma)^d for odd d (on SL_2(Z/2^f)).

*Proof.* eta^6 is a holomorphic function without zeros on H with eta(gamma z)^6 = psi_2(gamma) (cz + d)^3 eta(z)^6
for gamma in SL_2(Z); as the weight 3 is an integer, psi_2 is a homomorphism SL_2(Z) -> C^x, and psi_2(-1) = -1
(apply the formula to gamma = -1). psi_2(T) = e^{2 pi i 6/24} = i. The abelianisation of SL_2(Z) is generated by
the image of T (S^4 = 1 and (ST)^3 = S^2 give s = -3t and 12t = 0); so psi_2 has order 4 and its kernel contains
the commutator subgroup. It is trivial on Gamma(4): the abelianisation of SL_2(Z/4) is cyclic of order 4
generated by the image of T (checker, part C2), so the composition SL_2(Z) -> SL_2(Z/4) -> (abelianisation) is a
surjection onto a cyclic group of order 4, and SL_2(Z) has only one quotient of this kind, because its
abelianisation is cyclic of order 12. Every homomorphism SL_2(Z/2^f) -> A factors through the abelianisation of
SL_2(Z), which is generated by T, and T^{2^f} = 1; the kernel of SL_2(Z/2^f) -> SL_2(Z/2) = S_3 is a 2-group, so
there is no quotient of order 3, and Hom(SL_2(Z/2^f), A) is cyclic of order 4 generated by psi_2. Its square
is the unique element of order 2, and sgn is of order 2 and trivial on Gamma(2). Finally
alpha_d^{-1} T alpha_d = T^d, and two homomorphisms of SL_2(Z/2^f) to A that agree on T are equal. □

So for odd M the hypothesis of Lemma C holds with psi = psi_2 (composed with the projection of H to its
component SL_2(Z/2^f) at the prime 2, 2^f || m_0).

## 3. Functions with characters; square roots

**Definition.** For odd N let A^tw(N) be the set of functions g = F v with F in A(N) and v in E_3(N). Such a g
- lies in L_Q: v is a modular function for a congruence subgroup with rational coefficients in q^{1/24}
  ([D, Remark 5.1]);
- satisfies g∘gamma = theta(gamma) g for gamma in Gamma_0(N), where theta = theta_v is the character of v; theta is
  trivial on some Gamma(m) and on -1, and theta^8 = 1 (if v = w^3, then w^24 is in F_0(N) by (Lig)); so theta is
  2-primary;
- has the same zeros and poles on H as F, so all its orders on H are even;
- has an expansion g = c q^b W_g(q) with c in Q^x, b in (1/24)Z, W_g = W_F * prod_n (1 - q^n)^{s_n} in 1 + qQ[[q]],
  where F = lc(F) q^{b_F} W_F and s_n = sum_{delta | gcd(n, N)} c_delta.
W_g lies in Frac(Z_2[[q]]), and we put

    up_2(g) = up_2(F) * prod_n (1 - q^n)^{s_n},        pat(g) = pat(F) + (s_n mod 2)_n   in Pat.

This is up_2(W_g) in the sense of §1 (the second factor is a unit of Z_2[[q]] with constant term 1), so it
depends only on g, and pat is a homomorphism A^tw(N) -> Pat that extends pat on A(N) and satisfies
pat(v)_n = s_n mod 2 on E_3(N). We write A'^tw(N) for the subgroup of the F v with F in A'(N). Cubing does not
change exponents modulo 2: every w in E(N) has the same exponents modulo 2 as w^3 in E_3(N).

The operators B_r, U_r on Pat are those of [SELF_CONTAINED_SOURCE, §2.2]; modulo 2, (U_r e)_n = e_{nr} + [r does not divide n] e_n
for odd r.

**Lemma 3.1 (operations).** Let g = F v be in A^tw(N) and r an odd prime.
(a) g(rz) is in A^tw(rN), and pat(g(rz)) = B_r pat(g).
(b) If r | N: g^(r)(z) := prod_{j mod r} g(z + j/r) is a constant times an element of A^tw(lcm(N, r^2)), with
pattern B_r U_r pat(g); and g^b := g/g^(r) has pattern (1 - B_r U_r) pat(g), which is killed by U_r and agrees
with pat(g) on the n prime to r.
(c) If r^2 | N: U_r g (z) := prod_{j mod r} g((z + j)/r) is a constant times an element of A^tw(N/r), with pattern
U_r pat(g), and g^(r)(z) = (U_r g)(rz).

*Proof.* For F these are [SELF_CONTAINED_SOURCE, Lemma 2.3(a), (b), Corollary 2.4] and, for (c), [G, proof of Theorem G, a >= 2]
(the product is the norm of F(z/r) from Gamma_0(N/r) ∩ Gamma^0(r) to Gamma_0(N/r), with coset representatives
T^j). For eta: with zeta = e^{2 pi i/r} and prod_{j mod r} (1 - zeta^{jn} x^n) = 1 - x^{rn} (r not dividing n),
= (1 - x^n)^r (r | n), one finds

    prod_{j mod r} eta(z + j/r) = c_1 eta(rz)^{r+1}/eta(r^2 z),      prod_{j mod r} eta((z + j)/r) = c_2 eta(z)^{r+1}/eta(rz),

with constants c_1, c_2; and for r | delta, prod_j eta(delta(z + j/r)) = c_3 eta(delta z)^r,
prod_j eta(delta (z + j)/r) = c_4 eta((delta/r) z)^r. Applying this to each factor eta(delta z) of v (with z
replaced by delta z when r does not divide delta; then j -> delta j permutes the residues) shows that v^(r) is a
constant times an element of E_3(lcm(N, r^2)), and for r^2 | N that U_r v is a constant times an element of
E_3(N/r) (if r does not divide delta, then r delta divides N/r). The exponents s_n transform by B_r, B_r U_r and
U_r by the computation in the proof of [SELF_CONTAINED_SOURCE, Lemma 2.3], which is an identity for products
prod (1 - q^n)^{e_n} with arbitrary exponents. The statements on g^b are [SELF_CONTAINED_SOURCE, Corollary 2.4] with m = 1. □

**Lemma T (square roots).** Let g = F v with F in A(N) (N odd) and v an eta quotient of weight 0 with integral
exponents (of any level). Let r be a prime, or r = 1. Assume

    up_2(g) = V_0(q^r) * H(q)^2      with V_0, H in 1 + qZ_2[[q]]        (3.1)

(for r = 1: up_2(g) is a square; for a prime r this holds if pat(g)_n = 0 for all n not divisible by r). Put
R(z) = g(z + 1/r)/g(z) for a prime r and R = g for r = 1. Then R = G^2 with G in L_infty.

*Proof.* This is the proof of [SELF_CONTAINED_SOURCE, Lemma 3.1], with p = 2, applied to g. We list the points at which the
function g = F v differs from a function in A(N), and the resulting changes.

(i) Invariance. g is invariant under Gamma(m_g) for some m_g (a multiple of N). For gamma in Gamma(m_g r^2) the
matrix tau gamma tau^{-1}, tau = (1 1/r; 0 1), is congruent to 1 modulo m_g. So R is invariant under
Gamma(m_g r^2); its orders on H are even; it has a meromorphic square root G on H, and G∘gamma = ±G for gamma in
Gamma(m_g r^2). The kernel Gamma_psi of this sign character has finite index in SL_2(Z).

(ii) Expansions. g = c q^b W_g with b in (1/24)Z. For a prime r: R = xi^2 (1 + sum r_n q^n), where
xi^2 = e^{2 pi i b/r} is a root of unity of order dividing 24r and 1 + sum r_n q^n = W_g(zeta q)/W_g(q) has
coefficients in Q(zeta), zeta = e^{2 pi i/r}. As in [SELF_CONTAINED_SOURCE, Lemma 3.1(b)], G = xi S(q) with S the square root of
1 + sum r_n q^n with constant term 1. Take K = Q(zeta_{48 r}).

(iii) Weierstrass data. Let l be a prime. By [SELF_CONTAINED_SOURCE, Lemma 2.1] and [G, Lemma 2.1],
F = c_l q^{b_F} (pi_1/pi_2)^2 V_{l,F} with pi_1, pi_2 coprime distinguished polynomials in Z_l[q], non-zero at 0.
Hence W_g = nu_l^2 (pi_1/pi_2)^2 V_l with nu_l = pi_2(0)/pi_1(0) in Q_l^x and
V_l = V_{l,F} prod (1 - q^n)^{s_n} in 1 + qZ_l[[q]]; for l = 2, V_2 = up_2(g). So the identity (3.2) of [SELF_CONTAINED_SOURCE]
holds for S, with P_i replaced by pi_i, p by 2 and H_w the square root of V_l(zeta q)/V_l(q) in 1 + qO_w[[q]]
(for l = 2 it is H(zeta q)/H(q) by (3.1); for l odd it is given by the binomial series).

(iv) Clearing the poles. The zeros and poles of g on H are those of F. Define mu, Z, P, d, E and
Phi = Delta^{2d} E G as in [SELF_CONTAINED_SOURCE, Lemma 3.1(d)], with Z the set of zeros and poles of F on Y_0(N). The proof that
Phi is holomorphic on H, of weight 24 d for Gamma_psi ∩ Gamma(r^2), meromorphic at the cusps and in O_K[[q]] is
unchanged: it uses only (3.2), the polynomials pi_i and [SELF_CONTAINED_SOURCE, Lemma 2.2(b)] for the function F.

(v) Conjugates. For an integer a prime to 48 r let R_a(z) = g(z + a/r)/g(z) = e^{2 pi i a b/r} W_g(zeta^a q)/W_g(q).
Its expansion is sigma_a(R), where sigma_a is the automorphism zeta_{48r} -> zeta_{48r}^a of K: indeed
e^{2 pi i b/r} is a power of zeta_{24 r}. With R_a, E_a, G_a, Phi_a as in [SELF_CONTAINED_SOURCE, Lemma 3.1(e)], sigma_a(Phi) is the
expansion of Phi_a, the traces f_i = Tr_{K/Q}(alpha_i Phi) are holomorphic on H, modular of weight 24 d for a
subgroup of finite index, meromorphic at the cusps, with coefficients in Z, and [CDT] shows that they are
modular forms for a congruence subgroup. So Phi and G = Phi/(Delta^{2d} E) are modular for a congruence subgroup,
and G has coefficients in K.

(vi) The case r = 1. G = c' e^{2 pi i b z/2} S(q) with S^2 = W_g; by (iii), S = nu_l (pi_1/pi_2) H_l with H_l the
square root of V_l in 1 + qZ_l[[q]] (for l = 2 by (3.1)). This is (3.3) of [SELF_CONTAINED_SOURCE] with kappa_l = nu_l. With
s = d + ceil(|b|) + 1 the series Phi = Delta^s E G/c' has rational coefficients in q^{1/48}, and M Phi is in
Z[[q^{1/48}]] for a positive integer M (the primes l with pi_1 pi_2 != 1 are finitely many, by
[SELF_CONTAINED_SOURCE, Lemma 2.2(d)] for F). [CDT] applies to M Phi (a series in Z[[q_C^{1/24}]], q_C = e^{pi i z}). □

**Corollary 3.2.** Let g be in A^tw(N). Then pat(g) = 0 if and only if g = c G^2 with c in Q^x and G in L_Q.
In that case G∘gamma = psi(gamma) G for gamma in Gamma_0(N), with psi a character of finite order that is
trivial on some Gamma(m).

*Proof.* If pat(g) = 0, Lemma T (r = 1) gives g = G_0^2 with G_0 in L_infty; G_0 = c' q^{b/2} S(q) with
S = sqrt(W_g) in 1 + qQ[[q]], so G = G_0/c' is in L_Q and g = c'^2 G^2 with c'^2 = c in Q^x. Conversely, if
g = c G^2, Lemma Z shows that up_2(g) is a square. For gamma in Gamma_0(N): (G∘gamma/G)^2 = theta(gamma) is a
constant, so G∘gamma/G is a constant psi(gamma); psi is a homomorphism, and it is trivial on Gamma(m) if G is in
L_m. □

## 4. Characters

Let N be odd and m a multiple of 4N. A character of Gamma_0(N) is a homomorphism theta: Gamma_0(N) -> mu_infty
that is trivial on Gamma(m) for some m; it is 2-primary if its order is a power of 2. A character factors
through the image Q~ of Gamma_0(N) in SL_2(Z/m), which is the product over the primes l | m of the groups
G_l = { c = 0 mod l^{ord_l N} } in SL_2(Z/l^{e_l}), l^{e_l} || m. The matrices alpha_d = diag(1, d),
d in (Z/m)^x, normalise Q~ and each G_l: alpha_d^{-1} (a b; c e) alpha_d = (a, bd; c/d, e). We say that theta is
Galois-compatible (GC) if

    theta(alpha_d^{-1} gamma alpha_d) = theta(gamma)^d

for every sigma in G_Q, with d = eps(sigma) in Zhat^x (reduced modulo m in alpha_d), and every gamma.        (GC)

The same definitions are used for the group Gamma' = Gamma_0(M) ∩ Gamma^0(r) (r a prime not dividing M), whose
component at r is the group B of §2.

**Lemma 4.1.** Let Delta be Gamma_0(N) or Gamma_0(M) ∩ Gamma^0(r), and f in L_infty^x with f∘gamma = theta(gamma) f
for gamma in Delta. If for every sigma in G_Q the series sigma(f) is a constant multiple of f (for instance if f
is in L_Q), then theta is (GC).

*Proof.* Let f be in L_m and theta_L(q) = q(f)/f for q in the image of Delta; so theta_L(q) = theta(gamma)^{-1}
if q is the class of gamma. Let sigma in G_Q, d = eps(sigma), sigma(f) = c_sigma f. Applying sigma to
q(f) = theta_L(q) f gives (sigma q sigma^{-1})(c_sigma f) = sigma(theta_L(q)) c_sigma f, that is
theta_L(alpha_d^{-1} q alpha_d) = theta_L(q)^d by (1.1). □

**Lemma 4.2 (classification).** Let N be odd. The 2-primary characters of Gamma_0(N) are the maps

    gamma = (a b; c d) -> psi_2(gamma)^k * prod_{l | N} phi_l(d mod l),

with k in Z/4 and phi_l a character of F_l^x of 2-power order. Such a character is (GC) if and only if every
phi_l is 1 or the quadratic character chi_l; it is trivial on -1 if and only if (-1)^k prod phi_l(-1) = 1.

*Proof.* A 2-primary character is a product of homomorphisms G_l -> A. For l = 2, G_2 = SL_2(Z/2^f) and
Hom(G_2, A) is generated by psi_2 (Lemma 2.1). For l not dividing 2N, G_l = SL_2(Z/l^e) has no non-trivial
homomorphism to a 2-group (as in the proof of Lemma C, (1)(i), which holds for every odd prime). For l | N the
map G_l -> F_l^x, gamma -> d mod l, is a surjective homomorphism; the order of G_l is l^{3e-1-v} (l - 1) with
v = ord_l N, so the kernel is an l-group, and Hom(G_l, A) = Hom(F_l^x, A). Conjugation by alpha_d does not change
the entry d of gamma; so gamma -> phi_l(d) is (GC) if and only if phi_l = phi_l^{d'} for all odd d', that is
phi_l^2 = 1. psi_2 is (GC) by Lemma 2.1, and psi_2(-1) = -1. □

**Lemma 4.3 (the functions eps_l).** For an odd prime l let eps_l = (eta(z)/eta(lz))^3, an element of E_3(l).
Its character on Gamma_0(l) is theta_l = psi_2^{(1-l)/2} chi_l.

*Proof.* eps_l^8 = (eta(z)/eta(lz))^24 is in F_0(l) by (Lig); so theta_l is 2-primary. eps_l is in L_Q, so theta_l
is (GC) (Lemma 4.1) and trivial on -1; by Lemma 4.2, theta_l = psi_2^k chi_l^delta. From
eps_l(z + 1) = e^{2 pi i (1 - l)/8} eps_l(z), psi_2(T) = i and chi_l(T) = 1: k = (1 - l)/2 mod 4. It remains to
show delta = 1.
- l = 3 mod 4: theta_l(-1) = 1 gives (-1)^{(1-l)/2} chi_l(-1)^delta = 1; (1 - l)/2 is odd and chi_l(-1) = -1; so
  delta = 1.
- l = 5 mod 8: if delta = 0, then theta_l = psi_2^{(1-l)/2} = sgn (as (1 - l)/2 = 2 mod 4), and eps_l/gamma_3
  is invariant under Gamma_0(l) (gamma_3 has the character sgn, [G, Lemma 3.1(a)]). But Gamma_0(l) has an
  elliptic element of order 2 (l = 1 mod 4), fixing a point z_0 of SL_2(Z) i, and a Gamma_0(l)-invariant
  function has even order at z_0, whereas ord_{z_0}(eps_l/gamma_3) = -1. So delta = 1.
- l = 1 mod 8: if delta = 0, then theta_l = 1; eps_l is invariant under Gamma_0(l), with rational coefficients,
  so eps_l is in F_0(l) by (S2). The involution f -> f(-1/(lz)) preserves F_0(l) = Q(j(z), j(lz)) (it exchanges
  the two generators). From eta(-1/z) = (z/i)^{1/2} eta(z): eps_l(-1/(lz)) = l^{3/2}/eps_l(z). So l^{3/2}/eps_l
  would be in F_0(l), and its leading coefficient l^{3/2} would be rational. So delta = 1. □

**Lemma 4.4 (realisation).** Let N be odd and theta a 2-primary (GC) character of Gamma_0(N), trivial on -1.
Then theta is the character of a function s_theta = gamma_3^b prod_{l | N} eps_l^{delta_l} with b, delta_l in {0, 1}.

*Proof.* theta = psi_2^k prod chi_l^{delta_l} by Lemma 4.2. By Lemma 4.3, prod eps_l^{delta_l} has the character
psi_2^{k'} prod chi_l^{delta_l}, k' = sum delta_l (1 - l)/2. Both are trivial on -1, so k - k' is even, and
psi_2^{k - k'} = sgn^{(k - k')/2} is the character of gamma_3^b, b = (k - k')/2 mod 2. □

**Lemma 4.5 (rational eigenfunctions).** Let N be odd and g_1 in L_Q^x with g_1∘gamma = theta_1(gamma) g_1 for
gamma in Gamma_0(N), theta_1 a 2-primary character, and all orders of g_1 on H even. Then g_1 is in A^tw(N):
g_1 = F_1 v_1 with F_1 in A(N), v_1 in E_3(N).

*Proof.* theta_1 is (GC) and trivial on -1. Let s = gamma_3^b v_0 be the function of Lemma 4.4 for theta_1,
v_0 in E_3(N). Then F_0 = g_1/s is invariant under Gamma_0(N) and lies in L_Q; so F_0 is in F_0(N) by (S2), and
ord_w(F_0) = ord_w(g_1) - b [w in SL_2(Z) i] for w in H. If b = 0 we are done. Let b = 1. If Gamma_0(N) had an
elliptic element of order 2, with fixed point w_0 in SL_2(Z) i, then ord_{w_0}(F_0) would be even and odd. So
there is none, and N has a prime divisor l_0 = 3 mod 4 [Shi, Prop. 1.43]. The function
phi = gamma_3 eps_{l_0}^2 has the character sgn * psi_2^{1 - l_0} = sgn^{1 + (1 - l_0)/2} = 1 and rational
coefficients; so phi is in F_0(N), and F_0/phi has even orders on H. Hence
g_1 = (F_0/phi) (j - 1728) * eps_{l_0}^2 v_0, with (F_0/phi)(j - 1728) in A(N) and eps_{l_0}^2 v_0 in E_3(N). □

## 5. Descent along z -> rz at a prime r || N

**Lemma D2.** Let N = rM with M odd and r an odd prime not dividing M. Let g be in A^tw(N) with
pat(g)_n = 0 for all n not divisible by r. Then

    g(z) = g_1(rz) * k(z)^2

with g_1 in A^tw(M) and k in L_infty, and pat(g) = B_r pat(g_1). Moreover k_2(z) := k(z/r) satisfies
k_2∘gamma = kappa(gamma)^{-1} k_2 for gamma in Gamma' = Gamma_0(M) ∩ Gamma^0(r), where kappa is one of the characters
1, chi_r, chi_r psi_2 of Gamma' (chi_r = chi_r(d mod r), gamma = (a b; c d)); kappa = chi_r occurs only for
r = 1 mod 4 and kappa = chi_r psi_2 only for r = 3 mod 4.

*Proof.* The character theta of g is 2-primary (§3).

Step 1 (the class of g'). Let delta = diag(r, 1), g'(z) = g(z/r). Then Gamma' = delta Gamma_0(N) delta^{-1}, and
g'∘gamma' = theta'(gamma') g' for gamma' in Gamma', theta'(gamma') = theta(delta^{-1} gamma' delta). By Lemma T,
g(z + 1/r)/g(z) = G(z)^2 with G in L_infty. Choose m = r^e m_0 (r not dividing m_0, 4M | m_0) such that g' and
z -> G(z/r) lie in L = L_m, and let Q' ⊆ Q be as in §2, L_0 = L^Q = Qbar F_0(M). For q in Q put
c(q) = q(g')/g'. Then c(q) is a square in L for every q in Q: the set of such q is a subgroup; it contains Q'
(c(q') is a constant) and the class of T (c(T) = g'(z - 1)/g'(z) = G((z - 1)/r)^{-2}); and Q is generated by
Q' and T [SELF_CONTAINED_SOURCE, Lemma D, Step 0].

Step 2 (cohomology). Choose b(q) in L^x with b(q)^2 = c(q), taking for q' in Q' a constant beta(q') in A
(a square root of the root of unity c(q') of 2-power order). Then
omega(q_1, q_2) = b(q_1) q_1(b(q_2))/b(q_1 q_2) has square c(q_1) q_1(c(q_2))/c(q_1 q_2) = 1; it is a 2-cocycle of
Q with values in mu_2. On Q' x Q' it equals beta(q_1') beta(q_2')/beta(q_1' q_2'), the coboundary of the cochain
beta with values in A. So the image of the class of omega in H^2(Q, A) restricts to 0 in H^2(Q', A). By Lemma C
(with psi = psi_2, Lemma 2.1) this image is 0: there is a map beta_1: Q -> A with
omega(q_1, q_2) = beta_1(q_1) beta_1(q_2)/beta_1(q_1 q_2). As omega^2 = 1, theta_1 := beta_1^2 is a homomorphism
Q -> A. The map b_1 = b/beta_1 satisfies b_1(q_1) q_1(b_1(q_2)) = b_1(q_1 q_2); by (H90) for L/L_0 there is
k in L^x with b_1(q) = q(k)/k. Then c(q) = theta_1(q) q(k^2)/k^2, that is:

    g' = g_1^0 * k^2,     q(g_1^0) = theta_1(q) g_1^0   for all q in Q.

Step 3 (normalisation of characters). For a function f with q(f)/f constant for q in a group, write chi_f for
the homomorphism q -> q(f)/f. Homomorphisms Q' -> A are the pairs (phi_B, phi_H) of homomorphisms B -> A,
H -> A with phi_B(-1) phi_H(-1) = 1; homomorphisms B -> A are of the form phi(d mod r), because the kernel of
B -> F_r^x is an r-group; homomorphisms Q -> A are the phi_H with phi_H(-1) = 1 (Lemma C, (1)(i)); restriction
from Q to Q' is phi_H -> (1, phi_H), and it is injective.
k is an eigenfunction of Q', because k^2 = g'/g_1^0 is; let kappa = chi_k = (kappa_B, kappa_H). Its square
chi_{g'}/theta_1 is 2-primary, so kappa is 2-primary. Let lambda = kappa_H if kappa_H(-1) = 1 and
lambda = kappa_H psi_2^{-1} if kappa_H(-1) = -1. Then lambda is a homomorphism Q -> A; by (H90) there is
s in L^x with chi_s = lambda on Q. Replacing k by k/s and g_1^0 by g_1^0 s^2 we may assume

    kappa_H in {1, psi_2}.

Step 4 (Galois compatibility). The matrices alpha_d act on Q~ = SL_2(Z/r^e) x H and on Q~' componentwise. We use
(GC) for characters of Q, Q', B, H in the left-action form chi(alpha_d^{-1} q alpha_d) = chi(q)^d.
(i) g' is in L_Q; by Lemma 4.1 (its proof), chi_{g'} = (theta'_B, theta'_H) is (GC), and so are its components.
Since chi_{g'} = theta_1 kappa^2 on Q': theta'_B = kappa_B^2 and theta_1 = theta'_H kappa_H^{-2} with
kappa_H^2 in {1, sgn}. So theta_1 is (GC).
(ii) A rational eigenfunction for theta_1. The set E of s in L with q(s) = theta_1(q) s for all q in Q is an
L_0-vector space of dimension 1 (two non-zero elements differ by an element of L^Q). It is stable under G_Q:
for sigma in G_Q, d = eps(sigma), and s in E, q(sigma s) = sigma((sigma^{-1} q sigma)(s))
= theta_1(alpha_d q alpha_d^{-1})^d sigma(s) = theta_1(q) sigma(s) by (1.1) and (GC). Fix s != 0 in E, with
coefficients in a finite Galois extension K_1 of Q. Then c_sigma = sigma(s)/s lies in K_1 F_0(M), depends only
on the restriction of sigma to K_1, and c_{sigma tau} = c_sigma sigma(c_tau). By (H90) for K_1 F_0(M)/F_0(M),
c_sigma = u/sigma(u); so s_1 = u s is an element of E fixed by G_Q: s_1 is in L_Q. Write g_1^0 = s_1 g_0 with
g_0 in L_0^x. Then g'/s_1 = g_0 k^2 is in L_Q.
(iii) kappa_B is quadratic. Let sigma in G_Q, d = eps(sigma), and t = sigma(k)/k. Then t^2 = g_0/sigma(g_0) is in
L_0; so t is an eigenfunction of Q and chi_t is a homomorphism Q -> mu_2; it is trivial on the classes of the
elements (x, 1), x in SL_2(Z/r^e). For q' in Q': chi_{sigma(k)}(q') = sigma(chi_k(sigma^{-1} q' sigma))
= kappa(alpha_d q' alpha_d^{-1})^d. For q' the class of (x, 1), x in B, this is kappa_B(x)^d (conjugation by
alpha_d does not change the diagonal entries). Hence kappa_B^{d-1} = 1 for all d = eps(sigma); with d = -1:

    kappa_B^2 = 1,    so kappa_B in {1, chi_r}   and   theta'_B = 1.

(iv) Now kappa = (kappa_B, kappa_H) with kappa_B in {1, chi_r}, kappa_H in {1, psi_2} is (GC) (Lemma 2.1). So for
every sigma, chi_t = kappa(alpha_d . alpha_d^{-1})^d kappa^{-1} = 1 on Q'; as restriction is injective, chi_t = 1
and t is in L_0. Hence sigma(g_0)/g_0 = t^{-2} is in L_0^{x 2} for every sigma in G_Q.

Step 5 (a rational representative). By [SELF_CONTAINED_SOURCE, Lemma D, Step 5] with p = 2 (it uses only that the class of g_0 in
L_0^x/L_0^{x 2} is fixed by G_Q, that square roots with leading coefficient 1 are unique, and (H90)), there are
g_1^1 in F_0(M)^x and k_1 in L_0^x with g_0 = g_1^1 k_1^2. Put

    g_1 = s_1 g_1^1,      k_2 = k k_1;       then   g' = g_1 k_2^2.

g_1 is in L_Q, g_1∘gamma = theta_1(gamma)^{-1} g_1 for gamma in Gamma_0(M) with theta_1 2-primary, and
ord_w(g_1) = ord_w(g') - 2 ord_w(k_2) is even for every w in H. By Lemma 4.5, g_1 is in A^tw(M). k_2 is an
eigenfunction of Q' with chi_{k_2} = kappa (k_1 is Q-invariant), kappa = (kappa_B, kappa_H) with
kappa_B(-1) kappa_H(-1) = 1: kappa is 1, or chi_r (then chi_r(-1) = 1), or chi_r psi_2 (then chi_r(-1) = -1).
With k(z) := k_2(rz): g(z) = g'(rz) = g_1(rz) k(z)^2.

Step 6 (patterns). h = g(z)/g_1(rz) = k^2 has the expansion c q^b W with W = W_g(q)/W_{g_1}(q^r) in 1 + qQ[[q]].
By Lemma Z, up_2(W) is a square. As up_2 is a homomorphism and up_2(W_{g_1}(q^r)) = up_2(W_{g_1})(q^r)
(Lemma 3.1(a)), pat(g) = B_r pat(g_1). □

## 6. Elliptic points of order 2

Let N be odd. An elliptic element of Gamma_0(N) is an element gamma_0 of order 4 (so gamma_0^2 = -1 and
a + d = 0); its fixed point in H lies in SL_2(Z) i. They exist if and only if every prime divisor of N is
1 mod 4 [Shi, Prop. 1.43]; we then say that N is of type E (N = 1 is of type E). A function F in A(N) lies in
A'(N) if and only if ord_{z_0}(F) = 0 mod 4 at every fixed point z_0 of an elliptic element of Gamma_0(N)
(at such a point ord_{z_0}(F) is twice the order on Y_0(N); at the other points of H the order on Y_0(N) is
ord_z(F) or ord_z(F)/3). The function j - 1728 is in A(N), with order 2 at every point of SL_2(Z) i. Put

    A^#(N) = A'(N) * (j - 1728)^Z :   the F in A(N) such that ord_{z_0}(F) mod 4 is the same for all
                                      fixed points z_0 of elliptic elements of Gamma_0(N).

If N is not of type E, then A^#(N) = A'(N) = A(N). Since j - 1728 = gamma_3^2 with gamma_3 in L_Q, we have
pat(j - 1728) = 0 (Lemma Z).

**Lemma 6.1.** Let N be of type E and gamma_0 = (a b; c d) an elliptic element of Gamma_0(N). Then
sgn(gamma_0) = -1, and chi_l(d) = (-1)^{(l-1)/4} for every prime l | N. Consequently, if psi is a (GC) character
of finite order of Gamma_0(N), trivial on -1, then psi(gamma_0) is in {±1} and does not depend on gamma_0.

*Proof.* From a + d = 0 and ad - bc = 1: bc = -(a^2 + 1). If a is even, b and c are odd; if a is odd,
bc = 2 mod 4 and exactly one of b, c is odd. Thus gamma_0 ≢ 1 mod 2; its image in
SL_2(F_2) = S_3 has trace 0, so it is a transposition, and sgn(gamma_0) = -1. For l | N we have l | c, so
d^2 = -ad = -1 mod l and chi_l(d) = d^{(l-1)/2} = (-1)^{(l-1)/4} mod l. Write psi = psi' psi'' with psi' of 2-power
order and psi'' of odd order (both are powers of psi, hence (GC) and trivial on -1). Then
psi''(gamma_0)^4 = psi''(1) = 1, so psi''(gamma_0) = 1. By Lemma 4.2, psi' = psi_2^k prod chi_l^{delta_l} with
(-1)^k = 1 (all chi_l(-1) = 1); so psi' = sgn^{k/2} prod chi_l^{delta_l} and
psi'(gamma_0) = (-1)^{k/2 + sum delta_l (l-1)/4}. □

**Lemma 6.2.** Let f != 0 be a meromorphic function on H, gamma_0 in SL_2(Z) of order 4 with fixed point w_0,
and f∘gamma_0 = c f with a constant c. Then c = (-1)^{ord_{w_0}(f)}.

*Proof.* In the coordinate t = (z - w_0)/(z - conj(w_0)), gamma_0 acts by t -> -t (it has order 2 on H and fixes
t = 0). Write f = t^n u(t) with u(0) != 0, infinity; then f∘gamma_0 = (-1)^n t^n u(-t). □

**Lemma 6.3 (twist-norms).** Let r be an odd prime dividing N, N^b = lcm(N, r^2), F in A(N), and z_0 the fixed
point of an elliptic element gamma_0 of Gamma_0(N^b). Then ord_{z_0}(F^(r)) = ord_{z_0}(F) mod 4. Hence F in A'(N)
implies F^(r) in A'(N^b) and F/F^(r) in A'(N^b).

*Proof.* Let tau_j = (1 j/r; 0 1) and F_j = F∘tau_j. By the computation in the proof of [SELF_CONTAINED_SOURCE, Lemma 2.3(b)],
tau_j gamma_0 tau_{j'}^{-1} is in Gamma_0(N) for j' = j d/a mod r; here d = -a, so j' = -j and F_j∘gamma_0 = F_{-j}.
As gamma_0 fixes z_0, ord_{z_0}(F_j) = ord_{z_0}(F_{-j}). So
ord_{z_0}(F^(r)) = ord_{z_0}(F) + 2 sum_{j=1}^{(r-1)/2} ord_{z_0}(F_j), and each ord_{z_0}(F_j) = ord_{z_0 + j/r}(F)
is even. The last statement follows, because F^(r) is in A(N^b) [SELF_CONTAINED_SOURCE, Lemma 2.3(b)], an elliptic element of
Gamma_0(N^b) is one of Gamma_0(N), and A'(N) ⊆ A'(N^b). □

**Lemma 6.4 (squares).** Let N be of type E, F in A(N), v in E_3(N), and suppose pat(F v) = 0. Then F is in
A^#(N).

*Proof.* By Corollary 3.2, F v = c G^2 with G in L_Q an eigenfunction of Gamma_0(N) with a character psi of
finite order; psi is (GC) (Lemma 4.1) and trivial on -1. For an elliptic element gamma_0 with fixed point
z_0: ord_{z_0}(F) = ord_{z_0}(F v) = 2 ord_{z_0}(G), and (-1)^{ord_{z_0}(G)} = psi(gamma_0)^{±1} (Lemma 6.2) does not
depend on gamma_0 (Lemma 6.1). □

**Lemma 6.5 (depleted functions).** Let r be an odd prime with r^2 | N and g = F v in A^tw(N) with
U_r pat(g) = 0. Then F is in A^#(N).

*Proof.* We may assume that N is of type E. By Lemma 3.1(b), g^(r) = F^(r) v^(r) with v^(r) a constant times an
element of E_3(N), and pat(g^(r)) = B_r U_r pat(g) = 0. By Lemma 6.4, F^(r) is in A^#(N); by Lemma 6.3
(N^b = N), ord_{z_0}(F) = ord_{z_0}(F^(r)) mod 4 at every fixed point z_0 of an elliptic element. □

## 7. The induction

**Lemma 7.1 (Hecke relation).** Let L be odd, g = F v in A^tw(L) with F in A^#(L), and l a prime not dividing L
(l = 2 allowed). Then pat(g)_{nl} = pat(g)_n for all n >= 1.

*Proof.* pat(F)_{nl} = pat(F)_n by [G, Lemma H] (l odd) and [G, Lemma H2] (l = 2), which are stated for F in
A'(L)(j - 1728)^Z = A^#(L); and pat(v)_n = s_n depends only on gcd(n, L). □

**Lemma 7.2 (eta patterns).** Let L be odd. An element e of Pat is of the form pat(v') with v' in E_3(L) if and
only if e_n = eps(gcd(n, L)) for a function eps from the divisors of L to F_2 with eps(L) = 0.

*Proof.* pat(v')_n = sum_{delta | gcd(n, L)} c_delta, and the sum over all delta is 0. Conversely, by Moebius
inversion there are rho_delta in F_2 with sum_{delta | d} rho_delta = eps(d); their sum is eps(L) = 0, so they
lift to integers c_delta with sum 0; take v' = prod eta(delta z)^{3 c_delta}. □

For an odd N' >= 1 and a finite set I of odd primes not dividing N', let Lev(I; N') be the set of the
L = N' prod_{r in I} r^{w_r} with all w_r >= 2. Call g in A^tw(L) I-depleted if U_r pat(g) = 0 for all r in I.

**Proposition 7.3.** For every odd N' >= 1 the following statement S(N') holds:

    for every finite set I of odd primes not dividing N', every L in Lev(I; N') and every
    I-depleted g in A^tw(L):   pat(g) = pat(v') for some v' in E_3(L).

*Proof.* Strong induction on N'. Let I, L, g = F v be as in S(N'), e = pat(g).

Step 1: N' = 1. If I is empty, L = 1, v = 1 and F is in A(1) = Q^x (j - 1728)^Z Q(j)^{x 2}
([G, proof of Theorem G, a = 0]); so e = 0 = pat(1). Let I be non-empty. Then r^2 | L for r in I, and F is in
A^#(L) by Lemma 6.5. By Lemma 7.1, e_n depends only on (ord_r n)_{r in I}. The relation
(U_r e)_n = e_{nr} + [r does not divide n] e_n = 0 gives e_{nr} = e_n if r does not divide n and e_{nr} = 0 if
r | n. Hence e_n = e_1 prod_{r in I} [r^2 does not divide n]; this is eps(gcd(n, L)) with eps(L) = 0, and
Lemma 7.2 applies.

Step 2: N' > 1. Let r' be a prime divisor of N', w = ord_{r'}(N'), N'' = N'/r'^w, L_0 = L/r'^w, I' = I ∪ {r'}.

(a) Depletion. By Lemma 3.1(b), g^b = g/g^(r') is, up to a constant, in A^tw(L^b), where
L^b = lcm(L, r'^2) is in Lev(I'; N''); and pat(g^b) = (1 - B_{r'} U_{r'}) e is killed by U_{r'}, and by U_r for r
in I (U_r commutes with B_{r'} and U_{r'}). So g^b is I'-depleted, and by S(N'') and Lemma 7.2,
pat(g^b)_n = eps^b(gcd(n, L^b)). For n prime to r': e_n = pat(g^b)_n = eps_0(gcd(n, L_0)), where eps_0 is the
restriction of eps^b to the divisors of L_0.

(b) Choose integers c_delta (delta | L_0) with sum_{delta | d} c_delta = eps_0(d) mod 2 for all d | L_0, and put

    v_0 = prod_{delta | L_0} ( eta(delta z)/eta(r' delta z) )^{3 c_delta}      in E_3(L).

Then pat(v_0)_n = [r' does not divide n] eps_0(gcd(n, L_0)) = [r' does not divide n] e_n. So g_2 = g/v_0 is in
A^tw(L), and pat(g_2)_n = [r' | n] e_n is supported on the multiples of r'. For r in I,
(U_r pat(v_0))_n = [r' does not divide n] (U_r e)_n = 0; so g_2 is I-depleted.

(c) Descent. If r' || L, Lemma D2 gives g_1 in A^tw(L/r') with pat(g_2) = B_{r'} pat(g_1). If r'^2 | L, put
g_1 = U_{r'} g_2, a constant times an element of A^tw(L/r') with pat(g_1) = U_{r'} pat(g_2) (Lemma 3.1(c)); as
pat(g_2) is supported on the multiples of r', (B_{r'} U_{r'} pat(g_2))_n = [r' | n] pat(g_2)_n = pat(g_2)_n, so
again pat(g_2) = B_{r'} pat(g_1). In both cases g_1 is I-depleted, because B_{r'} is injective and commutes with
U_r. Now L/r' is in Lev(I; N'/r') and N'/r' < N'; by S(N'/r') there is v_1' in E_3(L/r') with
pat(g_1) = pat(v_1'). Then pat(g_2) = B_{r'} pat(v_1') = pat(v_1'(r'z)) and e = pat(v_0(z) v_1'(r'z)), with
v_0(z) v_1'(r'z) in E_3(L). □

Remark. The Hecke relations are used only in Step 1, for depleted functions; there the hypothesis F in A^#(L)
of Lemma 7.1 is supplied by Lemma 6.5. Step 2 uses no arithmetic input besides Lemma D2.

## 8. Proofs of the theorem and the corollaries

*Theorem 1.* The inclusions ⊇ are clear (pat is not needed: units, j - 1728 and squares are in A(N); units and
squares are in A'(N)). Let F be in A(N). By S(N) (I empty, L = N) there is v in E_3(N) with pat(F/v) = 0. By
Corollary 3.2, F = c v G^2 with c in Q^x and G in L_Q an eigenfunction of Gamma_0(N) with a character psi of
finite order. Since psi^2 = theta_v^{-1} is 2-primary, psi is 2-primary; it is (GC) (Lemma 4.1) and trivial on
-1. By Lemma 4.4 there is s = gamma_3^b prod_{l | N} eps_l^{delta_l} with the same character. Then h = G/s is
invariant under Gamma_0(N) and lies in L_Q, so h is in F_0(N) by (S2), and

    F = c * (j - 1728)^b * u * h^2,       u = v prod eps_l^{2 delta_l}  in E_3(N).

u = F/(c (j - 1728)^b h^2) is in F_0(N) and has no zeros or poles on H; so u is in U(N). This proves the first
equality. Now let F be in A'(N). If b = 1 and N is of type E: at the fixed point z_0 of an elliptic element,
ord_{z_0}(F) = 0 mod 4, ord_{z_0}(h^2) = 2 ord_{z_0}(h) = 0 mod 4 (h is Gamma_0(N)-invariant, Lemma 6.2),
ord_{z_0}(u) = 0 and ord_{z_0}(j - 1728) = 2; a contradiction. If b = 1 and N is not of type E, let l_0 = 3 mod 4
be a prime divisor of N; the function phi = gamma_3 eps_{l_0}^2 is in F_0(N) (proof of Lemma 4.5), and
j - 1728 = phi^2 eps_{l_0}^{-4} with eps_{l_0}^{-4} = (eta(l_0 z)/eta(z))^12 in U(l_0) by (Lig). In all cases F is in
Q^x U(N) F_0(N)^{x 2}. □

*Corollary 2.* As in [G, Corollary G1]. Induction on k for the functions: if div(F) = 2^k D + E with E cuspidal,
then F = c u G^{2^{k-1}} by the case k - 1, the divisor of G on Y_0(N) is 2D, so G = c' u' h^2 by Theorem 1. A point
P of J_0(N)(Q)[2^k] is [D] with D a rational divisor of degree 0 and 2^k D = div(F) (by (K)); then
F = c u h^{2^k}, and D - div(h) = div(u)/2^k is a rational cuspidal divisor of degree 0 representing P. Hence
J_0(N)(Q)[2^infty] ⊆ C(N) ⊆ C_N(Q) ⊆ J_0(N)(Q)_tors. Saturation: if 2D - E = div(F) with E rational cuspidal,
then F is in A'(N), F = c u h^2, and D - div(h) is rational cuspidal. □

*Corollary 3.* The p-primary parts of J_0(N)(Q)_tors: p = 2 by Corollary 2, p = 3 by [D, Corollary E],
p >= 5 by [SELF_CONTAINED_SOURCE, Corollary B]. The p = 3 input uses Yoo's theorem, whose proof relies on Mazur–Ohta
Eisenstein-ideal theory. □

*Corollary 4.* By Theorem 1, A(N) = Q^x U(N) (j - 1728)^Z F_0(N)^{x 2}; the orders of units are 0, those of
j - 1728 are 1, and those of squares are even, at every elliptic point of order 2. For the reformulation: a
divisor Z = sum_{x in S} x lies in 2 Div(X_0(N))(Q) + cuspidal + principal if and only if there is F in A(N) whose
order is odd exactly at the elliptic points in S. Subtracting |S|(infinity), this is the Mordell–Weil condition
x_S not in 2 J_0(N)(Q) + C(N). □

## 9. Remarks

1. Prime level. For N = r prime the proof reads: pat(F) depends only on ord_r(n) (Hecke relations at all
l != r, including 2); dividing by eps_r^{x_0} makes the pattern vanish off the multiples of r; Lemma D2 gives
F = eps_r^{x_0} g_1(rz) k^2 with g_1 a rational eigenfunction of SL_2(Z) with even orders, hence of pattern 0;
and inside Lemma D2, Step 4(iii) shows that the character of F eps_r^{-x_0} has trivial component at r, which
forces x_0 = 0 because the component of theta_r at r is chi_r (Lemma 4.3). So the 2-primary part of Mazur's
theorem J_0(r)(Q)_tors = C(r) is reproved, not used.
2. Where p = 2 differs from p >= 5 and p = 3. In [SELF_CONTAINED_SOURCE, Lemma D] the obstruction to the descent is killed by a
Galois element acting on mu_p by a scalar s^2 != 1; for p = 3 a norm of index prime to 3 is used. Neither is
available for p = 2 and r || N. Lemma C replaces them: the obstruction lies in the kernel of the restriction
from Q to Q' on H^2 with coefficients in mu_{2^infty}, and this kernel vanishes because SL_2(F_r) has quaternion
Sylow 2-subgroups and SL_2(Z/4) has a character of order 4 that is non-trivial on -1. The price is that the
descent only produces eigenfunctions with characters; these are controlled by Galois compatibility (Lemma 4.2).
3. Elliptic points. Corollary 4 is the analogue for p = 2 of [D, Corollary F]. It is a consequence of the
method, not an input: the Hecke relations are needed only for depleted functions, and for these the uniformity
at elliptic points follows from the fact that a Galois-compatible character takes the same value on all
elliptic elements of order 4 (Lemmas 6.1, 6.4, 6.5). Corollary 4 is a non-trivial statement on CM points of
discriminant -4 and can be used as a test of the proof; see §10 for N = 65.
4. Even levels are not treated. For 2 | N the unit part at 2 cannot be depleted at the prime 2, the Hecke
relation at 2 is not available, and the descent along z -> 2z has index 2 if 4 | N.
5. N = 65. Box–Gajović–Goodman, Theorem 4.2, together with §5.2.4 and Box §4.5, gives the full
Mordell–Weil group and its generators by a computer-assisted Magma computation. In the notation here,
Q_C = (1, 0) = G + T and D_1 = rho^*([Q_C - O]); the resulting description is
J_0(65)(Q) = Z D_1 ⊕ Z/2 ⊕ Z/84. The identification x_S ≡ -D_1 mod C(65), needed to compare
Corollary 4 at N = 65 with BGG, rests on the numerical identification in §10; it is not supplied by the abstract group-and-generators
statement alone.

## 10. Checks

Exact: the checker `verification/core/checkers/j0_two_odd/check_odd_level.py` (Python standard library, exact, no assert, fails closed, negative controls); see
its header for the list of parts. It covers the finite group facts used in Lemma C, Lemma 2.1, Lemma 4.2 and
Lemma D2 (Step 3), the characters of Lemma 4.3 computed from the transformation formula of eta with Dedekind
sums, the facts on elliptic elements of Lemma 6.1 and Lemma 6.3, and the product identities of Lemma 3.1. The
checks do not replace any step of the proof.

Screening only (floating point, PARI/GP; not part of the proof): two necessary conditions for Corollary 4 at
N = 65, the first level with elliptic points of order 2 that are not all conjugate. The curve X_0(65)/w_65 is
the elliptic curve E = 65a1 (y^2 + xy = x^3 - x), E(Q) = Z G + Z/2 T with G = (-1, 1), T = (0, 0); the four
elliptic points map to two rational points of E.
- `verification/screening/j0_odd/screen_cm65.gp`: the images are -G + T and -G. If one of them were in 2E(Q) + E(Q)_tors, the pull-back
  of a function on E would be a function on X_0(65) with odd order at exactly two of the four elliptic points,
  contradicting Corollary 4.
- `verification/screening/j0_odd/screen_branch65.gp`: the sum of the 8 branch points of X_0(65) -> E (the fixed points of w_65, CM by
  Z[sqrt(-65)]) minus 8 times the cusp is 2G. If it were an odd multiple of G modulo torsion, the class of the
  ramification divisor would give a point x of J_0(65)(Q) whose image in E is an odd multiple of G modulo
  torsion, and then again a function contradicting Corollary 4 would exist.
Both conditions hold. They are screening only, but they supply the numerical identification needed to compare
Corollary 4 at N = 65 with the Mordell–Weil data of [BGG, Theorem 4.2]. The exact checker also computes
H^{-1}(<w_65>, C(65)) to have order 4, so the two screens alone do not exclude a class x that is not
w_65-invariant modulo cuspidal classes. The numerical identification x_S ≡ -D_1 mod C(65) used in
Remark 9.5 is the identification supplied by this §10 computation.

## 11. References

- [SELF_CONTAINED_SOURCE], [G], [D]: see §0.
- [CDT] F. Calegari, V. Dimitrov, Y. Tang, The unbounded denominators conjecture, J. Amer. Math. Soc. 38 (2025).
- [BGG] J. Box, M. Gajović, B. Goodman, Cubic and quartic points on modular curves using generalised symmetric
  Chabauty, IMRN 2023(7), 5604–5659, Theorem 4.2.
- [CE] H. Cartan, S. Eilenberg, Homological algebra, Princeton, 1956 (Ch. XII, §7: cohomology of cyclic and
  generalized quaternion groups).
- [Gor] D. Gorenstein, Finite groups, 2nd ed., Chelsea, 1980 (Thm 5.4.10: p-groups with a unique subgroup of
  order p).
- [Shi] G. Shimura, Introduction to the arithmetic theory of automorphic functions, Princeton, 1971.
- (Lig), (S1), (S2), (K), (H90): as in [SELF_CONTAINED_SOURCE, §1].


