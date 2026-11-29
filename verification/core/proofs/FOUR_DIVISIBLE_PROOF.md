# The 2-primary rational torsion of J_0(N) for N divisible by 4, and the conclusion for all N

## 0. Results

p = 2 throughout. This file is the third part of a series; it uses the notation, conventions and numbering of

- [O] proofs/ODD_LEVEL_PROOF.md (odd levels; this file was written against version 1, sha256 b064637f32dedacb81adec2a16106eede7e7dde5748762e00d4ca9587b06ddaa; the public copy is of version 4, accepted source sha256 05359c7ea5b1dc0a3c6b161cd909342411f2c24fed01fd53ad24c46897464341),
- [E] proofs/TWICE_ODD_PROOF.md (levels 2M, M odd; accepted source sha256 cb4e6a9eb0837da0586189665ccb2cce88e0d9746f463331b32f1a2effe307e6; public copy hash in `verification/README.md`),

and, through them, of [SELF_CONTAINED_SOURCE], [G], [D] (see [O, §0]). F_0(N), U(N), A(N), A'(N), E(N), E_3(N), C(N), C_N(Q) are
as in [O, §0]; A^tw(N), up_2, pat, B_r, U_r as in [O, §3] (the definitions make sense for every N).

**Theorem 3.** For every N divisible by 4:

    A(N) = A'(N) = Q^x * U(N) * F_0(N)^{x 2}.

**Corollary 7 (the 2-part for all N).** For every N >= 1 and every k >= 1, a function in F_0(N)^x whose divisor on
Y_0(N) is divisible by 2^k lies in Q^x U(N) F_0(N)^{x 2^k}; hence

    J_0(N)(Q)_tors[2^infty] = C_N(Q)[2^infty] = C(N)[2^infty],

and C(N) is 2-saturated in J_0(N)(Q).

**Corollary 8 (the generalized Ogg conjecture).** For every N >= 1:  J_0(N)(Q)_tors = C_N(Q) = C(N).

Inputs of Corollary 8: Corollary 7 (p = 2); [D, Corollary E] (p = 3; it uses Yoo's theorem [Yoo2, Thm 1.4] at
some levels, hence the Eisenstein-ideal theory of Mazur and Ohta); [SELF_CONTAINED_SOURCE, Corollary B] (p >= 5). Theorem 3 and
Corollary 7 use: [O] and [E] in full; the unbounded-denominators theorem (through [O, Lemma T]); the Hecke
relation at odd primes [SELF_CONTAINED_SOURCE, Lemma H]; [G, Lemma H2] only through [O] (odd levels). They do not use Mazur's
theorem.

New in this file: the 2-primary characters of Gamma_0(2^a) (§2); the descent along z -> 2z of index 2 for
functions that are depleted at an odd prime (Lemma 3.5); the remark that this is the only case in which the
descent of index 2 is needed (§4); and the exclusion of constant patterns (Lemma 3.3).

## 1. Conventions and what carries over

(1) Galois compatibility. A character of Gamma_0(N) (or of Gamma_0(M) ∩ Gamma^0(r)) is a homomorphism theta to
mu_infty that is trivial on some Gamma(m). We use (GC) in the following form, which is what [O, Lemma 4.1]
proves and what is used in [O] and [E]:

    theta(alpha_d^{-1} gamma alpha_d) = theta(gamma)^d     for all d in Zhat^x and all gamma,        (GC)

where alpha_d = diag(1, d) acts on the image of the group in SL_2(Z/m) through d mod m, and a root of unity is
raised to the power d through d modulo its order. (For sigma in G_Q with eps(sigma) = d in Zhat^x, sigma acts on
all roots of unity by the d-th power, and by (1.1) on SL_2(Z/m)/{±1} through d mod m.) In [O, §4] the condition
is written with d in (Z/m)^x; this is the same condition when the order of theta divides m, and (GC) as stated
here does not depend on m. A character gamma -> phi(d mod l^k) is (GC) if and only if phi^2 = 1 (take d = -1 in
Zhat^x; conversely every element of Zhat^x is odd at 2). Components of (GC) characters are (GC), and psi_2 is
(GC) ([O, Lemma 2.1]). The left-action form is chi(alpha_d^{-1} q alpha_d) = chi(q)^d ([O, Lemma D2, Step 4]).

(2) From [O], valid for every level, with the same proofs: §1 ((BD), unit parts in fractional powers,
Lemma Z); Lemma C for every divisor M_1 of m_0, 4 | m_0 (the hypothesis holds with psi = psi_2 restricted to
Gamma_0(M_1); see [E, §1(2)]); the definition of A^tw(N) and of pat; Lemma 3.1 (odd primes r); Lemma T (for
r = 1 and for every prime r, including r = 2: [SELF_CONTAINED_SOURCE, Lemma 3.1] allows r = p, see [E, §1(3)]); Corollary 3.2;
Lemma 4.1; Lemma 4.3 (the functions eps_l = (eta(z)/eta(lz))^3, l an odd prime, with character
psi_2^{(1-l)/2} chi_l); Lemma 7.2 (eta patterns).

(3) Hecke relation at odd primes ([SELF_CONTAINED_SOURCE, Lemma H] with p = 2; see [E, §1(6)]): if F in A'(N) and l is an odd
prime not dividing N, then pat(F)_{nl} = pat(F)_n for all n. The same holds for g = F v in A^tw(N) with
F in A'(N), because pat(v)_n depends only on gcd(n, N).

(4) Elliptic points. If 4 | N, Gamma_0(N) has no elliptic element of order 4 [Shi, Prop. 1.43]; so A(N) = A'(N).

(5) From [E]: Lemma 2.4' (rational eigenfunctions at level 2M) and Proposition 7.3' (the statement S(2M') for
odd M').

Notation: zeta_8 = e^{2 pi i/8}; chi_{-4} and chi_8 are the Dirichlet characters modulo 4 and 8 with
chi_{-4}(d) = (-1)^{(d-1)/2} and chi_8(d) = 1 for d = ±1, = -1 for d = ±3 mod 8. For a function f such that
q(f)/f is a constant for all q in a subgroup of SL_2(Z/m)/{±1} we write chi_f(q) = q(f)/f (left action
q(f) = f∘gamma^{-1} for gamma lifting q, as in [O, Lemma D2, Step 3]); so chi_f(q) = theta(gamma)^{-1} if
f∘gamma = theta(gamma) f.

## 2. Characters of Gamma_0(2^a), a >= 2

Fix a >= 2. Let T = (1 1; 0 1), L_a = (1 0; 2^a 1), and for an odd integer t (or a unit t modulo 2^f) let D_t be
an element of Gamma_0(2^a) congruent to diag(t, t^{-1}) modulo 2^f. Let W be the map z -> -1/(2^a z).

**Lemma 2.1.** Let chi be a 2-primary character of Gamma_0(2^a).
(a) chi factors through the image G of Gamma_0(2^a) in SL_2(Z/2^f) for some f. Every element of G is uniquely
L^y D_t T^x with x in Z/2^f, t in (Z/2^f)^x, y in 2^a Z/2^f (where L^y = (1 0; y 1), T^x = (1 x; 0 1)).
chi(T)^8 = chi(L_a)^8 = 1. If a >= 3, chi(D_t) = 1 for t = 1 mod 2^a. If a = 2, chi(D_t) = 1 for t = 1 mod 4
whenever chi(T) = chi(L_2) = 1.
(b) For v = prod_{i=0}^{a} eta(2^i z)^{3 c_i} in E_3(2^a) (sum c_i = 0), with character theta_v (v∘gamma = theta_v(gamma) v):

    theta_v(T) = zeta_8^{sum_i 2^i c_i},        theta_v(L_a) = zeta_8^{- sum_i 2^{a-i} c_i}.

The map E_3(2^a) -> mu_8 x mu_8, v -> (theta_v(T), theta_v(L_a)), is surjective.
(c) There are v in E_3(2^a) and a character phi of (Z/2^a)^x with chi(gamma) = phi(d) theta_v(gamma) for all
gamma = (a' b; c d) in Gamma_0(2^a).
(d) Let v_8 = (eta(z)^2 eta(2z)/(eta(4z) eta(8z)^2))^3 in E_3(8). Its character on Gamma_0(8) is chi_8(d).
(e) chi is (GC) and trivial on -1 if and only if chi = theta_v for some v in E_3(2^a).

*Proof.* (a) chi is trivial on some Gamma(m); the image of Gamma_0(2^a) in SL_2(Z/m) is the product of its
components at the primes dividing m, the components at odd primes l are the groups SL_2(Z/l^e), and these have
no non-trivial homomorphism to a 2-group ([O, Lemma C, (1)(i)]). So chi factors through the component at 2.
For (alpha beta; gamma delta) in G the entry alpha is a unit, and
(1 0; y 1)(t 0; 0 t^{-1})(1 x; 0 1) = (t, tx; yt, ytx + t^{-1}); so t = alpha, x = beta/alpha, y = gamma/alpha.
Relations in G:

    D_t T^x D_t^{-1} = T^{t^2 x},     D_t^{-1} L^y D_t = L^{t^2 y},     T L^y = L^{y/t} D_t T^{1/t}   with t = 1 + y.

(The last one: T L^y = (1 + y, 1; y, 1), and (1 0; y/t 1)(t 0; 0 1/t)(1 1/t; 0 1) = (t, 1; y, y/t + 1/t) with
y/t + 1/t = 1.) The first two with t = 3 give chi(T)^8 = 1 and chi(L_a)^8 = 1. Write y = 2^a y_0. Since
x -> chi(T^x) and y_0 -> chi(L^{2^a y_0}) are homomorphisms, chi(T^x) = chi(T)^x and chi(L^y) = chi(L_a)^{y_0}, and
the third relation gives, for t = 1 + 2^a y_0,

    chi(D_t) = chi(T)^{1 - 1/t} chi(L_a)^{y_0 - y_0/t} = chi(T)^{2^a y_0/t} chi(L_a)^{2^a y_0^2/t}.        (2.1)

If a >= 3 the exponents are divisible by 8, so chi(D_t) = 1. If a = 2 the right side is 1 when
chi(T) = chi(L_2) = 1.

(b) theta_v is 2-primary ([O, §3]). v = c q^b (1 + ...) with b = sum 2^i 3 c_i/24; this gives theta_v(T). From
eta(-1/w) = (w/i)^{1/2} eta(w) with w = 2^{a-i} z: eta(2^i W z) = (2^{a-i} z/i)^{1/2} eta(2^{a-i} z); as sum c_i = 0,
v∘W = c' v^* with v^* = prod eta(2^{a-i} z)^{3 c_i} and a constant c'. As maps of H, W∘W = id and
L_a = W∘T^{-1}∘W. Hence v∘L_a = c' v^*∘T^{-1}∘W = c' theta_{v^*}(T)^{-1} v^*∘W = theta_{v^*}(T)^{-1} v∘W∘W
= theta_{v^*}(T)^{-1} v, and theta_{v^*}(T) = zeta_8^{sum 2^{a-i} c_i}.
Surjectivity: the exponent pairs (sum 2^i c_i, - sum 2^{a-i} c_i) modulo 8 of the vectors c = e_0 - e_1,
e_0 - e_a, e_{a-1} - e_a are (-1, -2^{a-1}), (1 - 2^a, 1 - 2^a), (-2^{a-1}, -1). For a >= 4 these are (-1, 0),
(1, 1), (0, -1); for a = 3: (-1, 4), (1, 1), (4, -1), and (-1, 4) + (1, 1) = (0, 5); for a = 2: (-1, -2),
(-3, -3), (-2, -1), and (-1, -2), (-2, -1) have determinant -3, a unit modulo 8. In all cases they generate
(Z/8)^2. (Checker, part E3.)

(c) By (a) and (b) there is v in E_3(2^a) with theta_v(T) = chi(T) and theta_v(L_a) = chi(L_a). The character
chi' = chi/theta_v is trivial on all T^x and L^y, and by (a) on D_t for t = 1 mod 2^a. So for
gamma = L^y D_t T^x: chi'(gamma) = chi'(D_t), and this depends only on t modulo 2^a; t is the upper left entry
of gamma, and t d = 1 mod 2^a. So chi'(gamma) = phi(d) with phi a character of (Z/2^a)^x.

(d) The exponents are c = (2, 1, -1, -2): sum 2^i c_i = -16 and sum 2^{3-i} c_i = 16. So theta_{v_8} is trivial
on T and L_3, and by the proof of (c), theta_{v_8}(gamma) = phi(d) with phi a character of (Z/8)^x. As v_8 is in
L_Q, theta_{v_8} is (GC) ([O, Lemma 4.1]); conjugation by alpha_{d'} does not change d, so phi^{d'} = phi for all
odd d', that is phi^2 = 1. Also phi(-1) = theta_{v_8}(-1) = 1. So phi is 1 or chi_8. If phi = 1, then v_8 is
invariant under Gamma_0(8) with rational coefficients, so v_8 is in F_0(8) by (S2), and so is v_8∘W (the map
f -> f∘W preserves F_0(8) = Q(j(z), j(8z))). But by the computation in (b), v_8∘W = c' v_8^* = c'/v_8 with
c' = prod_i (2^{3-i})^{3 c_i/2} = 2^{(3/2)(6 + 2 - 1)} = 2^{10} sqrt 2, which is irrational, whereas the leading
coefficient of a function in F_0(8) is rational. So phi = chi_8.

(e) theta_v is (GC) and trivial on -1 for v in E_3(2^a). Conversely let chi be (GC) and trivial on -1, and
chi = phi(d) theta_v as in (c). Then gamma -> phi(d) is (GC) and trivial on -1; as in (d), phi^2 = 1 and
phi(-1) = 1. The group (Z/2^a)^x is generated by -1 and 5; so phi is trivial, or a >= 3 and phi = chi_8. In the
second case chi = theta_{v_8 v} by (d) (restricted to Gamma_0(2^a) ⊆ Gamma_0(8)), and v_8 v is in E_3(2^a). □

Remark. For a = 2 the lemma says that the 2-primary characters of Gamma_0(4) that are trivial on -1 are exactly
the 64 characters theta_v, v in E_3(4). Examples (checker, part E3): sgn restricted to Gamma_0(4) is the
character of (eta(z)/eta(2z))^12, and psi_2 chi_{-4} is the character of (eta(z)^6 eta(4z)^4/eta(2z)^10)^3.

**Lemma 2.2 (classification and realisation).** Let N = 2^a M with a >= 2 and M odd. A 2-primary character of
Gamma_0(N) is (GC) and trivial on -1 if and only if it is the character theta_v of some v in E_3(N).

*Proof.* Characters of elements of E_3(N) are 2-primary, (GC) ([O, Lemma 4.1]) and trivial on -1. Conversely
let theta be 2-primary, (GC) and trivial on -1. As in [O, Lemma 4.2], theta is the product of its components at
the primes dividing m; the components at odd primes l not dividing N are trivial, those at l | M are
gamma -> phi_l(d mod l), and each component is (GC) (conjugation by alpha_d preserves each factor of the image
of Gamma_0(N)); so phi_l = chi_l^{delta_l} with delta_l in {0, 1}. Let w = prod_{l | M} eps_l^{delta_l}, an
element of E_3(N); by [O, Lemma 4.3], theta_w = psi_2^{k'} prod chi_l^{delta_l}. The character theta/theta_w is
2-primary, (GC) and trivial on -1, and its components at all odd primes are trivial; so it is a character of
Gamma_0(2^a) restricted to Gamma_0(N) (it factors through the component at 2, which is the image of
Gamma_0(2^a)), again (GC) and trivial on -1. By Lemma 2.1(e) it is theta_{v_2} with v_2 in E_3(2^a). So
theta = theta_{w v_2}. □

**Lemma 2.3 (rational eigenfunctions).** Let 4 | N and g_1 in L_Q^x with g_1∘gamma = theta_1(gamma) g_1 for gamma in
Gamma_0(N), theta_1 a 2-primary character, and all orders of g_1 on H even. Then g_1 = F_1 v_1 with F_1 in A(N)
and v_1 in E_3(N).

*Proof.* theta_1 is (GC) ([O, Lemma 4.1]) and trivial on -1. By Lemma 2.2, theta_1 = theta_{v_1} with v_1 in E_3(N).
Then F_1 = g_1/v_1 is invariant under Gamma_0(N) and lies in L_Q; so it is in F_0(N) by (S2), and its orders on H
are those of g_1. □

So for 4 | N no factor gamma_3 is needed: j - 1728 = gamma_3^2 lies in U(4) F_0(4)^{x 2}.

## 3. Descent lemmas

**Lemma 3.1 (descent at an odd prime r || N).** Let N = r M_1 with r an odd prime not dividing M_1 and 4 | M_1.
Let g be in A^tw(N) with pat(g)_n = 0 for all n not divisible by r. Then g(z) = g_1(rz) k(z)^2 with g_1 in
A^tw(M_1) and k in L_infty, and pat(g) = B_r pat(g_1).

*Proof.* The proof of [O, Lemma D2] applies with M = M_1. Steps 1, 2, 3, 4 and 6 do not use that M is odd (see
[E, Lemma D2'] for the list of what each step uses; Lemma C holds by §1(2)). Step 5 uses Lemma 2.3 in place of
[O, Lemma 4.5]. □

**Lemma 3.2 (the component at r).** Let N = r M_1 with r an odd prime not dividing M_1 (M_1 arbitrary). Let g be
in A^tw(N) with pat(g)_n = 0 for all n not divisible by r, and theta its character on Gamma_0(N). Then the
component of theta at r is trivial: theta(gamma) = 1 for every gamma in Gamma_0(N) with gamma = 1 modulo m/r^e
(r^e || m, theta trivial on Gamma(m)).

*Proof.* Steps 1 to 4(iii) of the proof of [O, Lemma D2] use only Lemma T, [SELF_CONTAINED_SOURCE, Lemma D, Step 0], Lemma C (for
M_1), the description of Hom(Q', A) and Hom(Q, A) in Step 3, Lemma 4.1 and (H90). They give theta'_B = 1, where
theta'(gamma') = theta(delta^{-1} gamma' delta) (delta = diag(r, 1)) is the character of g(z/r) on
Gamma_0(M_1) ∩ Gamma^0(r) and theta'_B is its component at r. For gamma' = (a b; c d):
delta^{-1} gamma' delta = (a, b/r; rc, d). The component of theta at r is of the form phi(d mod r)
([O, Lemma 4.2]); so theta'_B(gamma') = phi(d mod r), and phi = 1. □

**Lemma 3.3 (no constant pattern).** Let L >= 1 and g in A^tw(L) with pat(g)_n = t for all n >= 1. Then t = 0.

*Proof.* Let p be an odd prime not dividing L. Then g eps_p^{-t} is in A^tw(pL), and its pattern is
t - t [p does not divide n] = t [p | n]. By Lemma 3.2 (N = pL, r = p, M_1 = L) the component at p of its
character is trivial. The character of g on Gamma_0(pL) is the restriction of a character of Gamma_0(L); its
component at p is the restriction of a homomorphism SL_2(Z/p^e) -> A, hence trivial. The character of eps_p is
psi_2^{(1-p)/2} chi_p ([O, Lemma 4.3]), with component chi_p(d mod p) at p. So chi_p^t = 1 and t = 0. □

**Lemma 3.4 (the operator U_2).** Let 4 | L and g = F v in A^tw(L). Then U_2 g (z) := g(z/2) g((z+1)/2) is a
constant times an element of A^tw(L/2), and pat(U_2 g)_n = [n odd] pat(g)_n.

*Proof.* U_2 F is the norm of F(z/2) from Gamma_0(L/2) ∩ Gamma^0(2) to Gamma_0(L/2) (index 2, coset representatives
1 and T, because L/2 is even: [SELF_CONTAINED_SOURCE, Lemma D, Step 0]); its q-expansion F(q^{1/2}) F(-q^{1/2}) has rational
coefficients, and its orders on H are sums of orders of F. So U_2 F is in A(L/2). Its unit part is given by the
third product identity in the proof of [SELF_CONTAINED_SOURCE, Lemma 2.3] with r = 2 (the identities there hold for every prime
r): the exponents are (U_2 e)_n = 2 e_{2n} + [n odd] e_n. For eta: eta(w) eta(w + 1/2) = c eta(2w)^3/eta(4w)
(from prod (1 - (-q)^n) = (q^2;q^2)^3/((q;q)(q^4;q^4))); so for odd delta,
eta(delta z/2) eta(delta (z+1)/2) = c eta(delta z)^3/eta(2 delta z), and for even delta,
eta(delta z/2) eta(delta (z+1)/2) = c eta((delta/2) z)^2. As 4 | L, delta | L implies 2 delta | L/2 (delta odd) and
delta/2 | L/2 (delta even). So U_2 v is a constant times an eta quotient of level L/2 whose exponents are
divisible by 3 and have sum 2 * 0 = 0, with product exponents U_2 applied to those of v. (Checker, part E4.) □

**Lemma 3.5 (descent along z -> 2z, index 2, for depleted functions).** Let L = 2L' with L' even, and r an odd
prime with r^2 | L. Let g be in A^tw(L) with

    pat(g)_n = 0 for all odd n,        U_r pat(g) = 0.

Then g(z) = g_1(2z) k(z)^2 with g_1 in A^tw(L') and k in L_infty, and pat(g) = B_2 pat(g_1).

*Proof.* Notation: delta = diag(2, 1), g'(z) = g(z/2), Gamma' = Gamma_0(L') ∩ Gamma^0(2) = delta Gamma_0(L) delta^{-1}.
As L' is even, gamma -> b mod 2 is a homomorphism on Gamma_0(L') with kernel Gamma'; so Gamma' is normal of index
2 in Gamma_0(L'), and Gamma_0(L') is generated by Gamma' and T. g' lies in L_Q and is an eigenfunction of Gamma'
with a 2-primary character. For m divisible by 4L let L = L_m (the field), Q' ⊆ Q the images of
Gamma' ⊆ Gamma_0(L') in SL_2(Z/m)/{±1}, L_1 = L^{Q'}, L_0 = L^Q = Qbar F_0(L'). Then L_1/L_0 is a quadratic extension
with group generated by T. For a character chi of Q' put chi^T(q) = chi(T^{-1} q T); if f is an eigenfunction of
Q', so is T(f), and chi_{T(f)} = chi_f^T.

Step 1 (the function k_T). By Lemma T with r = 2 (hypothesis (3.1) holds because pat(g) vanishes at the odd
n), g(z + 1/2)/g(z) = G(z)^2 with G in L_infty. Hence

    T(g')/g' = g'(z - 1)/g'(z) = k_T^2,       k_T(z) := 1/G((z - 1)/2).

Choose m such that g' and k_T are in L. For q in Q': q(k_T)^2 = (qT)(g')/q(g') = T((T^{-1} q T)(g'))/q(g') is a
constant multiple of T(g')/g' = k_T^2. So k_T is an eigenfunction of Q'; its character phi := chi_{k_T} satisfies
phi^2 = chi_{g'}^T/chi_{g'}, so it is 2-primary.

Step 2 (the twist-norm). Let tau_x = (1 x/r; 0 1) and K = prod_{j=0}^{r-1} k_T∘tau_{2j} (enlarge m so that K is in
L). We claim

    chi_K = phi^r    on Q'.        (3.2)

It is enough to show K∘gamma = phi^R(gamma)^r K for gamma in Gamma', where k_T∘gamma = phi^R(gamma) k_T (so
phi^R(gamma) = phi(q)^{-1} for the class q of gamma). Let gamma = (a b; c d) in Gamma', and for 0 <= j < r let
j' in {0, ..., r-1} with j' = j d/a mod r (a is a unit modulo r because r | c); j -> j' is a bijection. The matrix
gamma_j = tau_{2j} gamma tau_{2j'}^{-1} has entries

    a + 2jc/r,     b + 2(jd - j'a)/r - 4 j j' c/r^2,     c,     d - 2j'c/r.

It is integral, because r^2 | L' | c and r | jd - j'a; its lower left entry is c, and its upper right entry is
congruent to b modulo 2, hence even. So gamma_j is in Gamma', and

    K∘gamma = prod_j k_T∘gamma_j∘tau_{2j'} = ( prod_j phi^R(gamma_j) ) K.

phi^R is the product of its components at the primes dividing m. (i) For an odd prime l | L' the component is
of the form phi_l(d mod l) (the kernel of d mod l in the component of Gamma' at l is an l-group), and the lower
right entry d - 2j'c/r of gamma_j is congruent to d modulo l (if l != r because l | c; if l = r because
r^2 | c). For odd l not dividing L' the component is trivial. (ii) The component phi_2 at 2 factors through
the image of Gamma' in SL_2(Z/2^f). Let r' be an integer with r r' = 1 mod 2^f. Modulo 2^f,
gamma_j = T^{2jr'} gamma T^{-2j'r'}, and T^2 is in Gamma'; so phi_2(gamma_j) = phi_2(gamma) phi_2(T^2)^{(j - j') r'}.
As sum_j (j - j') = 0, the product over j is phi_2(gamma)^r. Together: prod_j phi^R(gamma_j) = phi^R(gamma)^r. This
proves (3.2). (Checker, part E5.)

Step 3 (depletion). By [O, Lemma 3.1(b)] (r^2 | L), g^(r)(z) = prod_{j=0}^{r-1} g(z + j/r) is a constant times an
element of A^tw(L) with pattern B_r U_r pat(g) = 0. By [O, Corollary 3.2], g^(r) = c G_r^2 with G_r in L_Q an
eigenfunction of Gamma_0(L). Put G'(z) = G_r(z/2); it is in L_Q and an eigenfunction of Gamma' (enlarge m so that
G' is in L), with character psi' := chi_{G'}, which is (GC) by [O, Lemma 4.1]. Now
g^(r)(z/2) = prod_j g'(z + 2j/r); so

    K^2 = prod_j (T(g')/g')∘tau_{2j} = T(g^(r)(z/2))/g^(r)(z/2) = (T(G')/G')^2,

hence K = ± T(G')/G' and chi_K = psi'^T/psi'. With (3.2): phi^r = psi'^T/psi'. Let 2^s be the order of phi and r^* a
positive integer with r r^* = 1 mod 2^s. Put

    E = G'^{r^*}  in L_Q^x,      kappa = chi_E = psi'^{r^*};       then    phi = phi^{r r^*} = kappa^T/kappa = chi_{T(E)/E}.

Step 4 (Hilbert 90). Put g'' = g'/E^2 and y_T = k_T E/T(E). Then T(g'')/g'' = y_T^2, and chi_{y_T} = 1; so y_T is
in L_1. The element y_T T(y_T) of L_0 has square T^2(g'')/g'', which is a constant (T^2 is in Q' and g'' is an
eigenfunction of Q'); as Qbar is algebraically closed in L_0, y_T T(y_T) = c_1 is a constant. Let lambda in Qbar
with lambda^2 = 1/c_1. Then lambda y_T has norm 1 in L_1/L_0, and by (H90) there is k_0 in L_1^x with
lambda y_T = T(k_0)/k_0. Put

    k_1 = E k_0,        g_1^0 = g'/k_1^2 = g''/k_0^2.

Then T(g_1^0)/g_1^0 = y_T^2/(lambda y_T)^2 = c_1, and for q in Q', q(g_1^0)/g_1^0 = chi_{g''}(q). So g_1^0 is an
eigenfunction of Q (generated by Q' and T), with a character theta_1; theta_1 is 2-primary, because its
restriction to Q' is chi_{g'} kappa^{-2} and theta_1(T)^2 = theta_1(T^2).

Step 5 (Galois). Let sigma in G_Q, d = eps(sigma), and t = sigma(k_1)/k_1. As sigma(E) = E and sigma preserves
L_1 (G_Q normalises Q', [SELF_CONTAINED_SOURCE, §4]): t = sigma(k_0)/k_0 is in L_1. As sigma(g') = g': t^2 = g_1^0/sigma(g_1^0).
Now T(sigma(g_1^0)) = sigma((sigma^{-1} T sigma)(g_1^0)) = sigma(T^{d'}(g_1^0)) = sigma(c_1^{d'}) sigma(g_1^0)
= c_1 sigma(g_1^0), where d d' = 1 mod m (by (1.1), sigma^{-1} T sigma = alpha_d T alpha_d^{-1} = T^{d'}; c_1 is an
m-th root of unity and sigma raises it to the d-th power). So T(t^2) = t^2 and T(t) = ± t. The expansion of
k_1 at infinity is sum_{n >= n_0} a_n q^{n/m} with a_{n_0} != 0, that of sigma(k_1) is sum sigma(a_n) q^{n/m}; so t
has an expansion in non-negative powers of q^{1/m} with constant term sigma(a_{n_0})/a_{n_0} != 0. T multiplies the
coefficient of q^{n/m} by e^{-2 pi i n/m} and fixes the constant term. Hence T(t) = t, and t is in L_0.
Consequences: (i) sigma(g_1^0) = t^{-2} g_1^0 has the same character theta_1 on Q as g_1^0; since also
q(sigma(g_1^0)) = sigma((sigma^{-1} q sigma)(g_1^0)) = theta_1(alpha_d q alpha_d^{-1})^d sigma(g_1^0), the character
theta_1 is (GC). (ii) sigma(g_1^0)/g_1^0 is in L_0^{x 2} for every sigma.

Step 6 (a rational representative). As in [O, Lemma D2, Step 4(ii)]: the set of s in L with q(s) = theta_1(q) s
for all q in Q is a one-dimensional L_0-vector space, stable under G_Q by (i); with s = g_1^0 and (H90) for
K_1 F_0(L')/F_0(L') (K_1 a finite Galois extension of Q containing the coefficients of g_1^0) one finds u in L_0^x
such that s_1 = u g_1^0 is in L_Q. Put g_0 = g_1^0/s_1 = u^{-1} in L_0^x. By (ii), sigma(g_0)/g_0 is in L_0^{x 2} for
all sigma; by [SELF_CONTAINED_SOURCE, Lemma D, Step 5] with p = 2, g_0 = g_1^1 k'^2 with g_1^1 in F_0(L')^x and k' in L_0^x. Put

    g_1 = s_1 g_1^1,      k_2 = k' k_1;      then   g' = g_1 k_2^2.

g_1 is in L_Q, it is an eigenfunction of Gamma_0(L') with the 2-primary character theta_1, and
ord_w(g_1) = ord_w(g') - 2 ord_w(k_2) is even for all w in H. So g_1 is in A^tw(L'): by Lemma 2.3 if 4 | L', and by
[E, Lemma 2.4'] if L' = 2 mod 4. With k(z) = k_2(2z): g(z) = g_1(2z) k(z)^2. Finally, as in
[O, Lemma D2, Step 6] and [E, Lemma N2]: h = g(z)/g_1(2z) = k^2 has an expansion c q^b W with c in Q^x and
W = W_g(q)/W_{g_1}(q^2); by Lemma Z, up_2(W) is a square; and up_2(W_{g_1}(q^2)) = up_2(W_{g_1})(q^2) (if P is a
distinguished polynomial, so is P(q^2)). So pat(g) = B_2 pat(g_1). □

Remark. Without the depletion hypothesis the class of phi in H^1(<T>, Hom(Q', A)) (characters phi with
phi phi^T = 1, modulo the characters kappa^T/kappa) is the obstruction to the conclusion of Steps 3 and 4; the
quadratic Dirichlet characters modulo the odd primes dividing L are T-invariant and give non-trivial elements
of this group. Lemma 3.5 is not claimed without the hypothesis U_r pat(g) = 0; it is not needed (§4).

## 4. The induction

Recall the statement S(N') of [O, Proposition 7.3]: for every finite set I of odd primes not dividing N', every
L in Lev(I; N') (L = N' prod_{r in I} r^{w_r}, w_r >= 2) and every I-depleted g in A^tw(L) (U_r pat(g) = 0 for
r in I), there is v' in E_3(L) with pat(g) = pat(v'). It holds for odd N' ([O, Proposition 7.3]) and for
N' = 2M', M' odd ([E, Proposition 7.3']).

**Proposition 4.1.** S(N') holds for every N' divisible by 4.

*Proof.* Strong induction on N' (over all positive integers; the cases 4 ∤ N' are known). Let N' = 2^a M' with
a >= 2 and M' odd, and let I, L, g = F v be as in S(N'), e = pat(g).

Case A: M' > 1. Let r' be a prime divisor of M', w = ord_{r'}(N'), N'' = N'/r'^w, L_0 = L/r'^w. Steps (a), (b),
(c) of [O, Proposition 7.3, Step 2] apply verbatim: (a) g^b = g/g^(r') is, up to a constant, an (I ∪ {r'})-depleted
element of A^tw(lcm(L, r'^2)), and lcm(L, r'^2) is in Lev(I ∪ {r'}; N''); by S(N'') its pattern is an eta pattern,
so e_n = eps_0(gcd(n, L_0)) for n prime to r'. (b) There is v_0 in E_3(L) with pat(v_0)_n = [r' does not divide n] e_n,
and g_2 = g/v_0 is I-depleted with pattern supported on the multiples of r'. (c) If r' || L, Lemma 3.1 gives
g_1 in A^tw(L/r') with pat(g_2) = B_{r'} pat(g_1); if r'^2 | L, g_1 = U_{r'} g_2 ([O, Lemma 3.1(c)]) has the same
property. g_1 is I-depleted, L/r' is in Lev(I; N'/r'), and S(N'/r') gives pat(g_1) = pat(v_1'). So
e = pat(v_0(z) v_1'(r'z)).

Case B1: M' = 1 and I non-empty. So L = 2^a L_I with L_I = prod_{r in I} r^{w_r}, and 4 | L. By Lemma 3.4, U_2 g is
a constant times an element of A^tw(L/2) with pattern ([n odd] e_n)_n; it is I-depleted, because U_r commutes
with U_2. As L/2 is in Lev(I; 2^{a-1}), S(2^{a-1}) gives v_1 in E_3(L/2) ⊆ E_3(L) with pat(v_1)_n = [n odd] e_n. Put
g_2 = g/v_1 in A^tw(L): pat(g_2)_n = [n even] e_n, and U_r pat(g_2) = 0 for r in I (U_r commutes with the
multiplication by [n even]). Fix r in I; then r^2 | L, and Lemma 3.5 gives g_2(z) = g_1(2z) k(z)^2 with g_1 in
A^tw(L/2) and pat(g_2) = B_2 pat(g_1). As B_2 is injective and commutes with U_r, g_1 is I-depleted; by S(2^{a-1})
there is v_1' in E_3(L/2) with pat(g_1) = pat(v_1'). So e = pat(v_1(z) v_1'(2z)), and v_1(z) v_1'(2z) is in E_3(L).

Case B2: M' = 1 and I empty. So L = 2^a and g = F v with F in A(2^a) = A'(2^a) (§1(4)), v in E_3(2^a).
(i) g is in A^tw(3 * 2^a), and by [O, Lemma 3.1(b)] g^b = g/g^(3) is, up to a constant, a {3}-depleted element of
A^tw(9 * 2^a), with pat(g^b)_n = e_n for n prime to 3. Since 9 * 2^a is in Lev({3}; 2^a), Case B1 (which uses only
S(2^{a-1})) gives pat(g^b)_n = eps^b(gcd(n, 9 * 2^a)) for a function eps^b on the divisors of 9 * 2^a. So for n prime
to 3: e_n = eps(gcd(n, 2^a)), where eps is the restriction of eps^b to the divisors of 2^a.
(ii) By the Hecke relation at l = 3 (§1(3)), e_{3n} = e_n for all n. Hence e_n = eps(gcd(n, 2^a)) for all n.
(iii) eps(2^a) = 0. Indeed, the function d -> eps(d) - eps(2^a) on the divisors of 2^a vanishes at 2^a; by
[O, Lemma 7.2] there is v'' in E_3(2^a) with pat(v'')_n = eps(gcd(n, 2^a)) - eps(2^a). So g/v'' is in A^tw(2^a) and
has the constant pattern eps(2^a). By Lemma 3.3, eps(2^a) = 0.
By (ii), (iii) and [O, Lemma 7.2], e = pat(v') with v' in E_3(2^a). □

Remarks. (1) The descent of index 2 (Lemma 3.5) is used only in Case B1, where a depleted prime is available.
(2) Hecke relations are used only in the base cases N' = 1 ([O]), N' = 2 ([E]) and in Case B2 (at l = 3).
(3) The Hecke relation at the prime 2 ([G, Lemma H2]) is used only at odd levels.

## 5. Proofs

*Theorem 3.* A(N) = A'(N) by §1(4), and the inclusion ⊇ is clear. Let F be in A(N). By S(N) (I empty, L = N)
there is v in E_3(N) with pat(F/v) = 0. By [O, Corollary 3.2], F = c v G^2 with c in Q^x and G in L_Q an
eigenfunction of Gamma_0(N) with a character psi of finite order; psi^2 = theta_v^{-1} is 2-primary, so psi is
2-primary; it is (GC) ([O, Lemma 4.1]) and trivial on -1. By Lemma 2.2, psi = theta_s for some s in E_3(N). Then
h = G/s is invariant under Gamma_0(N) and lies in L_Q, so h is in F_0(N) by (S2), and F = c u h^2 with
u = v s^2 in E_3(N). As u = F/(c h^2) is in F_0(N) and has no zeros or poles on H, u is in U(N). □

*Corollary 7.* For odd N this is [O, Corollary 2]; for N = 2 mod 4, [E, Corollary 5]. For 4 | N it follows from
Theorem 3 as [O, Corollary 2] follows from [O, Theorem 1]: induction on k for the functions (if
div(F) = 2^k D + E with E cuspidal, then F = c u G^{2^{k-1}} by the case k - 1, the divisor of G on Y_0(N) is 2D, so
G = c' u' h^2); a point P of J_0(N)(Q)[2^k] is [D] with 2^k D = div(F) by (K), F = c u h^{2^k}, and
D - div(h) = div(u)/2^k is a rational cuspidal divisor of degree 0; so
J_0(N)(Q)[2^infty] ⊆ C(N) ⊆ C_N(Q) ⊆ J_0(N)(Q)_tors. Saturation: if 2D - E = div(F) with E rational cuspidal, then
F = c u h^2 and D - div(h) is rational cuspidal. □

*Corollary 8.* The p-primary parts of J_0(N)(Q)_tors: p = 2 by Corollary 7; p = 3 by [D, Corollary E]; p >= 5 by
[SELF_CONTAINED_SOURCE, Corollary B]. Each of them equals C(N)[p^infty] = C_N(Q)[p^infty]. □

## 6. Remarks

1. Levels 2^a. For a <= 4 the curve X_0(2^a) has genus 0 and Theorem 3 is elementary. For a >= 5 the proof passes
through the level 9 * 2^a: a function at level 2^a is compared with its 3-depletion.
2. A posteriori the conclusion of Lemma 3.5 holds without the depletion hypothesis: if g in A^tw(L) has a
pattern supported on the even n, then by Proposition 4.1 and [O, Corollary 3.2], g = c v' G^2 with v' in E_3(L),
and the exponents of v' at the odd divisors of L are even, so v' = v_1(2z) w(z)^2 with v_1 in E_3(L/2) and w an
eta quotient of weight 0. The proof does not use this.
3. Dependence. Theorem 3 depends on [O] and [E] in full. The only inputs from outside the series are those of
[O]: [SELF_CONTAINED_SOURCE] (Lemma 3.1 with the unbounded-denominators theorem, Lemma D Steps 0 and 5, Lemma H, Lemmas 2.1-2.3),
[G] (Lemma 2.1, Lemma 3.1(a), Lemmas H and H2, the case a = 0 of Theorem G), [D, Remark 5.1], and standard
facts (Ligozat's criterion, [Shi, Prop. 1.43, Thm 3.52], the cohomology of generalized quaternion groups).

## 7. Checks

Exact: the divisible-by-four checker (Python standard library, exact, no assert, fails closed, negative controls,
identical output under -I and -I -O); parts E1-E5, see its header. It covers the relations of Lemma 2.1(a) and
the order of the abelianisation of the image of Gamma_0(2^a) in SL_2(Z/2^f) for (a, f) = (2,5), (3,6), (4,7), (5,8)
(128, 256, 512, 1024, in accordance with Lemma 2.1(c)); the characters of Lemma 2.1(b), (d) and of the Remark
after it, computed from the transformation formula of eta with Dedekind sums; the identities of Lemma 3.4; and
the matrices of Lemma 3.5, Step 2. It does not replace any step of the proof.

Consequence test (exact integer linear algebra in PARI/GP, not a standard-library checker; scripts copied
from the second referee's independent code for [O], the external survey files): for the 51 levels N divisible by 4
listed in the external divisible-by-four survey (N <= 256) the 2-primary part C_2 of C(N) is compared with the group K_2 of
elements of H_1(X_0(N), Z) ⊗ Q_2/Z_2 that are fixed by complex conjugation and killed by T_l - l - 1 for ten odd
primes l not dividing N; K_2 contains J_0(N)(Q)[2^infty]. Result (the recorded survey output): C_2 ⊆ K_2 at all
levels, and K_2 = C_2 at the 15 levels N = 20, 28, 32, 36, 44, 52, 76, 92, 108, 116, 124, 148, 172, 188, 196; at
those levels Corollary 7 is confirmed independently of the proof. At the other 36 levels K_2 is larger and
nothing can be concluded (for instance N = 24, where J_0(24)(Q) = C(24) is of order 8 and K_2 has order 16).

## 8. References

[O], [E]: see §0. [SELF_CONTAINED_SOURCE], [G], [D], [CDT], [Shi], (Lig), (S2), (K), (H90): as in [O]. [Yoo2] H. Yoo, The rational
torsion subgroup of J_0(N), Adv. Math. 426 (2023).
