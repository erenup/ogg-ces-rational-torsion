# The 3-primary rational torsion of J_0(3^v M), v >= 2, M a product of primes = 2 mod 3

This file uses the notation, the conventions of §1.1, Lemmas 1.1, 2.1-2.3 and 3.1 and the proofs of Lemma 2.4 and Proposition 5.1 of proofs/MAIN_PROOF.md (the lemmas are stated there for every prime p), and Yoo's theorem for p = 3 at the levels 3M. It does not use Theorem A of proofs/SELF_CONTAINED_PROOF.md.

## 0. Result

Let p = 3 throughout. For an integer N let A(N) be the group of F in F_0(N)^x whose order at every point of H is divisible by 3, U(N) the group of rational modular units, C(N) the group of classes of degree-0 rational cuspidal divisors.

Let Fam be the set of integers N = 3^v M with v >= 1, gcd(M, 3) = 1, every prime divisor of M congruent to 2 mod 3, and (v, M) != (1, 1).

**Theorem 3.** Let N be in Fam with 9 | N. Then

    A(N) = Q^x U(N) F_0(N)^{x 3}      and      J_0(N)(Q)_tors[3^infty] = C_N(Q)[3^infty] = C(N)[3^infty].

Examples: N = 3^v (v >= 2), 2*3^v, 4*3^v, 5*3^v, 8*3^v, 10*3^v, 11*3^v, ... (v >= 2).

- Strongest earlier results: for p = 3 Yoo's theorem [Yoo2, Thm 1.4] requires 9 ∤ N (and, if 3 | N, a prime divisor of N congruent to -1 mod 3). For 9 | N the 3-part was known only at isolated levels where the whole torsion group has been computed (for instance 27, 36, 45, 54, 72, 81; see [Yoo2, §1] and [Lup]).
- For N = 3^v the proof is independent of Yoo's theorem.

**Theorem 2' (level lowering at 3).** Let N be in Fam with 9 | N. Then every F in A(N) is of the form

    F(z) = c * u(z) * F_0(z) * F_1(3z) * h(z)^3,

with c in Q^x, u in U(N), h in F_0(N), and F_0, F_1 in A(N/3).

In contrast with the case p >= 5 (Theorem 2 of MAIN_PROOF.md) a unit u is needed: the statement without u is false for N = 27 (Remark 1 after Lemma D there).

Section 6 contains a statement valid for every N divisible by 9, without condition on the other prime divisors (Proposition 4: classes with trivial pattern are classes of modular units).

## 1. Preliminaries

(E1) No elliptic points of order 3. The number of elliptic points of order 3 of X_0(N) is 0 if 9 | N, and prod_{l | N} (1 + (-3/l)) otherwise, with (-3/3) = 0 and (-3/l) = -1 for l = 2 mod 3 [Shi, Prop. 1.43]. So X_0(N) has no elliptic point of order 3 for N in Fam. Hence, for N in Fam and F in F_0(N)^x: F lies in A(N) if and only if the divisor of F on Y_0(N) is divisible by 3 (ord_z(F) = e_z ord_x(F) with e_z in {1, 2}).

(E2) By (E1), for N in Fam and g in A(N) hypothesis (3.0) of MAIN_PROOF.md holds. So Lemma 2.2(c) and Lemma 3.1 of that file apply with p = 3. Lemmas 2.1, 2.3 and the proof of Lemma 2.4 there do not depend on p (Lemma 2.4 needs p^2 | N and (3.0)).

(E3) Base cases. Say that P(N) holds if A(N) = Q^x U(N) F_0(N)^{x 3}.
- P(9) holds: X_0(9) has genus 0. For F in A(9) write div(F) = 3D + E with D a divisor over Q supported on Y_0(9) and E cuspidal (possible by (E1)). The divisor D - deg(D)(infty) has degree 0, so it is the divisor of some h in F_0(9), and F/h^3 is in U(9).
- P(3M) holds for M > 1 as in Fam. By Yoo's theorem (p = 3, 9 ∤ 3M, and 3M has a prime divisor congruent to -1 mod 3), J_0(3M)(Q)[3^infty] = C(3M)[3^infty]. Then the proof of Proposition 5.1(i) of MAIN_PROOF.md applies word for word: it uses p >= 5 only to write div(F) = pD + E, which here follows from (E1).

(E4) Two units. Let N be in Fam with 9 | N and N != 9.
- t_9 = (eta(z)/eta(9z))^3 lies in U(9) ⊆ U(N) (conditions (L1)-(L4) at level 9). Its cube root kappa = eta(z)/eta(9z) = q^{-1/3} prod (1-q^n)/(1-q^{9n}) has rational coefficients, and kappa(z+1) = e^{-2 pi i/3} kappa(z). The pattern of t_9 mod 3 is zero (its product exponents are 3 and 0).
- v_0 = (eta(3z)/eta(9z))^4 if 27 | N; v_0 = (eta(3z)/eta(3 l z))^{16} if 9 || N, where l is a prime divisor of M (it exists because N != 9). In both cases v_0 lies in U(N): conditions (L1)-(L4) hold at level 27, respectively 9l. Moreover v_0 = q^{b_v} * (a series in q^3 with rational coefficients), with b_v = -1, respectively b_v = 2(1 - l) = 1 mod 3. So

      v_0(z + 1/3) = omega_v v_0(z)   with omega_v = e^{2 pi i b_v/3} a primitive cube root of unity.

  In particular up_3(v_0) is a series in q^3.

(the exact 3-primary checker checks the conditions (L1)-(L4) and the exponents b_v.)

## 2. Characters of Gamma'

Let N be in Fam with 9 | N, N' = N/3, a = ord_3(N') >= 1. Let Lambda' = Gamma_0(N'), Gamma' = Gamma_0(N') ∩ Gamma^0(3) = delta Gamma_0(N) delta^{-1}, delta = diag(3,1), T = (1 1; 0 1). Fix m divisible by N, L = L_m, and let Q' ⊆ Q be the images of Gamma' ⊆ Lambda' in SL_2(Z/m)/{±1}. We use the conventions of §1.1 of MAIN_PROOF.md: q in Q acts on L on the left, q(f) = f∘gamma^{-1}; for sigma in G_Q with eps(sigma) = d mod m, sigma q sigma^{-1} = alpha_d^{-1} q alpha_d with alpha_d = diag(1,d). The group Q acts on Hom(Q', mu_3) (when Q' is normal) by (q.phi)(q') = phi(q^{-1} q' q).

**Lemma 2.1.** (a) The map chi_b: (a b; c d) -> b/d mod 3 is a homomorphism Lambda' -> Z/3 with kernel Gamma'. So Q' is normal in Q, and Q/Q' is cyclic of order 3, generated by the class of T.

(b) Identify mu_3 with Z/3 by e^{2 pi i/3} -> 1. Then Hom(Q', mu_3) is contained in the span V of the three homomorphisms Gamma' -> Z/3

    phi_b(gamma) = (b/3)/d,    phi_c(gamma) = (c/3^a)/a,    phi_d(gamma) = (eps_d d - 1)/3   (eps_d = ±1, eps_d d = 1 mod 3),

all taken mod 3, for gamma = (a b; c d). These three homomorphisms factor through Q' and are linearly independent.

(c) T.phi_c = phi_c,     T.phi_d = phi_d + [a = 1] phi_c,     T.phi_b = phi_b + phi_d - [a = 1] phi_c.

(d) With iota(gamma) = alpha_{-1} gamma alpha_{-1}^{-1} = (a, -b; -c, d): phi_b∘iota = -phi_b, phi_c∘iota = -phi_c, phi_d∘iota = phi_d.

*Proof.* (a) For gamma, gamma' in Lambda' we have 3 | c, so ad = 1 mod 3, a = d mod 3, and the upper right and lower right entries of gamma gamma' are a b' + b d' and d d' mod 3; so b''/d'' = (a/d) b'/d' + b/d = b'/d' + b/d mod 3.

(b) By the Chinese remainder theorem the image of Gamma' in SL_2(Z/m) is a product over the primes l | m of groups G_l ⊆ SL_2(Z/l^e), l^e || m, and a homomorphism to mu_3 that is trivial on -1 is a product of homomorphisms of the G_l.
- l != 3, l ∤ N: G_l = SL_2(Z/l^e). A homomorphism to mu_3 is trivial on the normal l-subgroup ker(SL_2(Z/l^e) -> SL_2(F_l)), and SL_2(F_l) has no quotient of order 3 for l != 3 (it is perfect for l >= 5, and SL_2(F_2) = S_3).
- l | N, l != 3: G_l = {c = 0 mod l^{ord_l N}}. The kernel of G_l -> (Z/l)^x, gamma -> d mod l, is an l-group, and 3 ∤ l - 1 by the definition of Fam. So Hom(G_l, mu_3) = 0.
- l = 3: G_3 = {3 | b, 3^a | c}. By the factorisation gamma = (1 0; c/a 1) diag(a, 1/a) (1 b/a; 0 1) it is generated by (1 3; 0 1), (1 0; 3^a 1) and the diagonal matrices; the diagonal group modulo ±1 is cyclic. So Hom(G_3, mu_3) has dimension at most 3.
The three maps are homomorphisms on Gamma' (for phi_b and phi_c as in (a), using 3 | b and 3^a | c; for phi_d because d'' = d d' + c b' = d d' mod 9 and (1+3x)(1+3y) = 1 + 3(x+y) mod 9); they depend only on gamma mod N, and they are linearly independent (evaluate on (1 3; 0 1), (1 0; 3^a 1), diag(4^{-1}, 4)).

(c), (d) Direct computation with T^{-1} gamma T = (a - c, a + b - c - d; c, c + d), using ad = 1 mod 9: if d = eps_d (1 + 3t), then a = eps_d (1 - 3t) mod 9 and (a - d)/3 = eps_d t mod 3; and c/3 = 0 mod 3 if a >= 2, while (c/3)/d = phi_c(gamma) if a = 1. (All identities of (a)-(d) are verified exhaustively modulo 81 by the exact 3-primary checker.) □

Put N_0 = T - 1 as an endomorphism of V. Then N_0^3 = 0, T^{-1} = 1 - N_0 + N_0^2, and

- if a >= 2: N_0 phi_b = phi_d, N_0 phi_d = N_0 phi_c = 0;
- if a = 1: N_0 phi_b = phi_d - phi_c, N_0 phi_d = phi_c, N_0 phi_c = 0.

In both cases N_0 phi_b != 0 and N_0 phi_c = 0.

**Lemma 2.2.** Let c in V satisfy c∘iota = T^{-1}.c. Then c is a multiple of N_0 phi_b.

*Proof.* Write c = x phi_b + y phi_c + w phi_d. If a >= 2: c∘iota = -x phi_b - y phi_c + w phi_d and T^{-1}.c = x phi_b + y phi_c + (w - x) phi_d; so x = y = 0 and c = w phi_d = w N_0 phi_b. If a = 1: T^{-1}.c = x phi_b + (w - x) phi_d + (2x + y - w) phi_c; so x = 0, w = 2y, and c = y (phi_c - phi_d) = -y N_0 phi_b. (Verified by enumeration of all 27 vectors in check_p3.py.) □

## 3. The descent lemma at 3

**Lemma D_3.** Let N be in Fam with 9 | N and N != 9. Let g in A(N) with up_3(g) = V_0(q^3) H(q)^3, V_0, H in 1 + qZ_3[[q]]. Then

    g(z) = c * t_9(z)^lambda * v_0(z)^j * g_1(3z) * h(z)^3

with c in Q^x, lambda, j in {0,1,2}, g_1 in A(N/3), h in F_0(N)^x.

*Proof.* Put g'(z) = g(z/3). It is Gamma'-invariant with rational coefficients in q^{1/3}. By Lemma 3.1 of MAIN_PROOF.md (with p = 3; its hypotheses (3.0) and (3.1) hold by (E2) and by assumption), g'(z+1)/g'(z) = G(z/3)^3 with G a congruence modular function with coefficients in Q(zeta_9). Choose m divisible by N such that G(z/3) and kappa(z/3) lie in L = L_m. Let L_1 = L^{Q'}, L_0 = L^Q = Qbar F_0(N').

Step A (making the class T-invariant over L_1). The class of g' in L^x/L^{x 3} is fixed by Q' and by T, hence by Q (Lemma 2.1(a)). For q in Q the function q(g')/g' lies in L_1, because Q' is normal in Q, and in L^{x 3}. Let c_q in Hom(Q', mu_3) be the character q' -> q'(k)/k of a cube root k in L of q(g')/g' (it does not depend on the choice of k). Then:
- c_{q_1 q_2} = c_{q_1} + q_1.c_{q_2}: a cube root of (q_1 q_2)(g')/g' = q_1(q_2(g')/g') * q_1(g')/g' is q_1(k_2) k_1, and q'(q_1(k_2))/q_1(k_2) = q_1( (q_1^{-1} q' q_1)(k_2)/k_2 ).
- For sigma in G_Q: c_{sigma q sigma^{-1}} = sigma.c_q, where (sigma.phi)(q') = sigma(phi(sigma^{-1} q' sigma)). Indeed sigma(g') = g', so sigma(k) is a cube root of (sigma q sigma^{-1})(g')/g', and q'(sigma k)/(sigma k) = sigma( (sigma^{-1} q' sigma)(k)/k ).
Take for sigma the complex conjugation. Then eps(sigma) = -1, so by (1.1) sigma T sigma^{-1} = T^{-1} and sigma^{-1} q' sigma = iota(q'); and sigma acts on mu_3 by inversion. So c_{T^{-1}} = -c_T∘iota. The cocycle relation for T T^{-1} = 1 gives c_{T^{-1}} = -T^{-1}.c_T. Hence

    c_T∘iota = T^{-1}.c_T.        (3.1)

By Lemma 2.1(b), c_T lies in V, and by Lemma 2.2, c_T = mu_0 N_0 phi_b for some mu_0 in F_3.

Now kappa'(z) = kappa(z/3) is in L, kappa'^3 = t_9(z/3) is in L_1, and kappa' has rational coefficients. Let omega in V be the character of kappa' on Q'. As sigma(kappa') = kappa' for the complex conjugation, omega = sigma.omega = -omega∘iota, so by Lemma 2.1(d) omega has no phi_d-component. The class of (1 3; 0 1) in Q' multiplies kappa' by a primitive cube root of unity (kappa(z ∓ 1) = e^{±2 pi i/3} kappa(z)), and phi_b, phi_c, phi_d take the values 1, 0, 0 on this element; so the phi_b-component of omega is ±1. Hence omega = ±phi_b + e phi_c and N_0 omega = ±N_0 phi_b.

Replacing g by g t_9^lambda replaces g' by g' kappa'^{3 lambda} and c_T by c_T + lambda N_0 omega (a cube root of T(kappa'^3)/kappa'^3 is T(kappa')/kappa', with character T.omega - omega). Choose lambda in {0,1,2} with mu_0 ± lambda = 0. The new g is in A(N) and still satisfies the hypothesis on up_3 (the pattern of t_9 is zero). So we may assume c_T = 0, that is:

    T(g')/g' is the cube of an element of L_1.        (3.2)

Step B (cyclic descent). Let F' be the field of Gamma'-invariant modular functions with rational coefficients in q^{1/3} (so F' = {f(z/3): f in F_0(N)}), and put E_1 = Q(zeta_3) F', E_0 = Q(zeta_3) F_0(N'). The automorphism T of L preserves E_1 (it multiplies the coefficient of q^{n/3} by a power of zeta_3, and Gamma' is normal in Lambda'), its fixed field in E_1 is E_0, and E_1/E_0 is cyclic of degree 3. Put v'(z) = v_0(z/3); it is in F', and T(v') = omega_v^{-1} v' with omega_v a primitive cube root of unity by (E4). So E_1 = E_0(v'), and tt := v'^3 is in F_0(N') and is not a cube in E_0.

Write g' = c' q^{b'/3} (1 + ...). Choose j in {0,1,2} with b' + j b_v = 0 mod 3 and put g'' = g' v'^j. Then y := T(g'')/g'' lies in E_1, has order 0 at infinity and leading coefficient 1, and by (3.2) it is a cube in L_1 (T(v')/v' is a constant, hence a cube). Let k' be its cube root in L_1 with leading coefficient 1. The coefficients of k' lie in Q(zeta_3) (they are determined by those of y), so k' is in E_1 (the elements of L_1 = Qbar ⊗_Q F' with coefficients in Q(zeta_3) form E_1). The norm of k' from E_1 to E_0 has cube N(y) = 1 and leading coefficient 1 (T preserves the leading coefficient of a series of order 0), so it equals 1. By (H90) for the cyclic extension E_1/E_0, k' = T(k)/k with k in E_1^x. Then g_0 := g''/k^3 is fixed by T: g_0 is in E_0.

Step C (descent from Q(zeta_3) to Q). Let sigma be the complex conjugation; it acts on E_1 and E_0, and sigma(g'') = g''. So sigma(g_0)/g_0 = (k/sigma(k))^3 lies in E_0 ∩ E_1^{x 3} = E_0^{x 3} * tt^Z (Kummer theory for E_1 = E_0(v')). Write sigma(g_0) = g_0 h_s^3 tt^n. Applying sigma again and using sigma(tt) = tt: tt^{2n} is in E_0^{x 3}, so 3 | n. Hence sigma(g_0)/g_0 is a cube in E_0. Divide g_0 by its leading coefficient; then sigma(g_0)/g_0 has leading coefficient 1, and sigma(g_0) = g_0 h_s^3 with h_s in E_0 of leading coefficient 1. Then (h_s sigma(h_s))^3 = 1 and h_s sigma(h_s) has leading coefficient 1, so h_s sigma(h_s) = 1, and by (H90) for the quadratic extension E_0/F_0(N') there is k_1 in E_0^x with h_s = k_1/sigma(k_1). So g_1 := g_0 k_1^3 is fixed by sigma: g_1 is in F_0(N'). We have g'' = c_1 g_1 w^3 with c_1 a constant and w in E_1. Put h'' = w/lc(w) and c_0 = lc(g'')/lc(g_1) in Q^x. Then h''^3 = g''/(c_0 g_1) has rational coefficients and leading coefficient 1, so sigma(h'') = h'' and h'' is in F'. The orders of g_1 on H are those of g'' minus 3 times those of h'', hence divisible by 3: g_1 is in A(N').

Going back to the variable z, with h(z) = h''(3z) in F_0(N): g(z) t_9(z)^lambda v_0(z)^j = c_0 g_1(3z) h(z)^3. As t_9 and v_0 are units, this gives the assertion (with exponents -lambda, -j mod 3 and h changed by a unit). □

## 4. Proofs

*Proof of Theorem 2'.* If N = 9 use P(9) (take F_0 = F_1 = 1). Otherwise let F in A(N). By the proof of Lemma 2.4 of MAIN_PROOF.md (valid for p = 3 by (E2)), F_0(z) = prod_{j mod 3} F((z+j)/3) is in A(N/3), and g = F/F_0 is in A(N) with up_3(g) = V_0(q^3) H^3. Apply Lemma D_3. □

*Proof of Theorem 3.* Induction on v = ord_3(N) >= 2. P(N/3) holds by (E3) if v = 2 (then N/3 = 3M with M > 1, or N = 9 and P(9) holds directly), and by induction if v >= 3 (N/3 is in Fam and divisible by 9). By Theorem 2', F = c u F_0(z) F_1(3z) h^3 with F_0, F_1 in A(N/3) = Q^x U(N/3) F_0(N/3)^{x 3}; the pull-backs of units under z -> z and z -> 3z are units. So P(N) holds. The statement on torsion follows as in Proposition 5.1(iii) of MAIN_PROOF.md: its proof (devissage from 3 to 3^k and the Kummer description) uses p only through (E1). Finally C(N) ⊆ C_N(Q) ⊆ J_0(N)(Q)_tors. □

## 5. Remarks

1. Where the hypothesis on M is used: Lemma 2.1(b). If a prime l = 1 mod 3 divides N, then Hom(Q', mu_3) contains the Dirichlet characters of order 3 modulo l; they are fixed by T and by iota, relation (3.1) does not constrain their coefficients in c_T, and they are not coboundaries. We do not know how to exclude them.
2. For p >= 5 the group Gamma' is not normal in Lambda', and the argument of MAIN_PROOF.md (a Galois element acting by an inner automorphism) replaces Steps A-C.
3. The units t_9 and v_0 are the "fractional eta" phenomena that make Lemma D of MAIN_PROOF.md false for p = 3.
4. Exact numerical test (the exact point-count checker). For the 21 levels N of Fam with 9 | N <= 250 the checker computes ord_3 #C(N) and the bound B_3(N) = min_l ord_3 #J_0(N)(F_l) over the first 8 primes l ∤ N. In all cases ord_3 #C(N) <= B_3(N). Equality holds at 11 levels: N = 9, 18, 27, 36, 45, 72, 81, 99, 144, 207, 225; at these levels the statement of Theorem 3 on torsion is proved by the computation alone. At the 10 levels N = 54, 90, 108, 135, 153, 162, 180, 198, 216, 243 the bound is larger and nothing is concluded from the computation (for N = 54 the group J_0(54)(Q)_tors is known and equals C(54), see [Yoo2, §1]). The sharper test of proofs/MAIN_PROOF.md, §7.2 (the exact Eisenstein-kernel checker, which is valid for p = 3 when Gamma_0(N) has no element of order 3) gives the same partition: at the 11 levels above the group E^+(N, 3) has the same invariant factors as C(N)[3^infty]; at the 10 other levels it is larger. At these levels there are elliptic curves whose optimal curve has less rational 3-power torsion than another curve of its isogeny class (for example 54b1 and 54b3, with torsion of order 3 and 9, and 243a1 and 243a2, with torsion of order 1 and 3), which is the situation of §7.1, item 1 there.

## 6. A statement for all N divisible by 9

In this section N is any integer divisible by 9 (no condition on the other prime divisors), 3^v || N, and p = 3. As in (E1), X_0(N) has no elliptic point of order 3, so A(N) is the group of F in F_0(N)^x whose divisor on Y_0(N) is divisible by 3. Let

    f_b(z) = (eta(z)/eta(3z))^4,     f_c(z) = f_b(3^{v-1} z),     u_b = f_b^3,     u_c = f_c^3.

By (Lig), u_b is in U(3) and u_c is in U(3^v); so u_b and u_c are in U(N). The functions f_b, f_c have rational Fourier coefficients (in q^{1/3}), and up_3(u_b), up_3(u_c) are cubes.

**Proposition 4.** Let 9 | N and let F in A(N) be such that up_3(F) is a cube in 1 + qZ_3[[q]]. Then

    F = c * u_b^i * u_c^j * h^3      with c in Q^x, i, j in {0, 1, 2}, h in F_0(N)^x.

In particular F is in Q^x U(N) F_0(N)^{x 3}.

In the language of proofs/SELF_CONTAINED_PROOF.md, §2.2 (pat(F) = (e_n mod 3)_n, where up_3(F) = prod (1-q^n)^{e_n}): for 9 | N, a function F in A(N) with pat(F) = 0 is a constant times a unit times a cube. So F in A(N) lies in Q^x U(N) F_0(N)^{x 3} if and only if pat(F) is the pattern of a rational modular unit.

*Proof.* (1) A cube root. By Lemma 3.1 of proofs/SELF_CONTAINED_PROOF.md, case r = 1, F = G^3 with G a modular function for some Gamma(m_1) whose expansion in q^{1/3} has algebraic coefficients. (That proof uses the hypothesis p >= 5 only through Lemma 2.2(c), that is, through the fact that the divisor of F on Y_0(N) is divisible by p; this holds here.) Let m be a common multiple of m_1 and 3N, L = L_m, and Q_0 the image of Gamma_0(N) in SL_2(Z/m)/{±1}. Then G is in L, and psi(q) = q(G)/G is a homomorphism Q_0 -> mu_3.

(2) Complex conjugation. Let sigma be the complex conjugation. As F has rational coefficients, sigma(G) is a cube root of F, so sigma(G) = zeta G with zeta in mu_3. For q in Q_0 this gives psi(q) = q(sigma G)/sigma(G) = sigma( (sigma^{-1} q sigma)(G)/G ) = sigma(psi(sigma^{-1} q sigma)). By (1.1), sigma^{-1} q sigma = iota(q) with iota(a b; c d) = (a, -b; -c, d), and sigma acts on mu_3 by inversion. Identifying mu_3 with Z/3:

    psi = - psi∘iota.

(3) The cubic characters of Q_0. As in the proof of Lemma 2.1(b), Hom(Q_0, mu_3) is the direct sum of the groups Hom(G_l, mu_3) over the primes l | m, where G_l is the image of Gamma_0(N) in SL_2(Z/l^e), l^e || m.
- l ∤ N: Hom(G_l, mu_3) = 0.
- l | N, l != 3: the kernel of G_l -> (Z/l)^x, gamma -> d mod l, is an l-group; so every homomorphism G_l -> mu_3 is of the form gamma -> chi(d mod l) for a character chi of (Z/l)^x.
- l = 3: G_3 = {3^v | c} is generated by (1 1; 0 1), (1 0; 3^v 1) and the diagonal matrices (by the factorisation used in Lemma 2.1(b)), so Hom(G_3, mu_3) has dimension at most 3; and chi_b(gamma) = b/d, phi_c(gamma) = (c/3^v)/a, phi_d(gamma) = (eps_d d - 1)/3 (all mod 3; eps_d = ±1 with eps_d d = 1 mod 3) are three linearly independent homomorphisms G_3 -> Z/3 (for phi_d use 9 | c).

The homomorphisms gamma -> chi(d mod l) and phi_d are unchanged by composition with iota, whereas chi_b∘iota = -chi_b and phi_c∘iota = -phi_c. So the relation psi = -psi∘iota says that the components of psi at the primes l != 3 and its phi_d-component are equal to their negatives; hence they vanish, and

    psi = x chi_b + y phi_c     with x, y in F_3.

(4) The characters of f_b and f_c. From eta(z+1) = e^{2 pi i/24} eta(z) and eta(-1/z) = (z/i)^{1/2} eta(z) we get f_b(z+1) = e^{-2 pi i/3} f_b(z) and f_b(W z) = 9/f_b(z) for W(z) = -1/(3z). Since z/(3kz+1) = W(W(z) - k), this gives f_b(z/(3kz+1)) = e^{-2 pi i k/3} f_b(z) for every integer k. Hence, with T = (1 1; 0 1) and Lam = (1 0; 3^v 1), and using v >= 2:

    f_b∘T = e^{-2 pi i/3} f_b,     f_b∘Lam = f_b,     f_c∘T = f_c,     f_c∘Lam = e^{-2 pi i/3} f_c

(for the last two: f_c(z+1) = f_b(3^{v-1}z + 3^{v-1}), and f_c(Lam z) = f_b(w/(3w+1)) with w = 3^{v-1}z). The functions f_b, f_c are invariant under Gamma(3^{v+1}), meromorphic at the cusps, with rational Fourier coefficients; so they lie in L, and u_b, u_c lie in F_0(N). Let psi_b, psi_c: Q_0 -> mu_3 be their characters. By (2) and (3), applied to f_b and f_c (which are fixed by sigma), psi_b and psi_c are combinations of chi_b and phi_c. Since chi_b(T) = 1, chi_b(Lam) = 0, phi_c(T) = 0, phi_c(Lam) = 1, the displayed formulas give psi_b = ± chi_b and psi_c = ± phi_c.

(5) Conclusion. Choose i, j in {0, 1, 2} with psi = i psi_b + j psi_c, and put k = G f_b^{-i} f_c^{-j}. Then k is in L and is fixed by Q_0, so k is in Qbar F_0(N); and k^3 = F u_b^{-i} u_c^{-j} has rational coefficients. Put h = k/lc(k). Then h^3 = k^3/lc(k^3) has rational coefficients and h has leading coefficient 1; so tau(h) = h for all tau in G_Q (tau(h)^3 = h^3 and lc(tau(h)) = 1), h is in F_0(N), and F = lc(k^3) u_b^i u_c^j h^3. □

Remarks.
1. Proposition 4 is the analogue for p = 3 of Lemma I of proofs/SELF_CONTAINED_PROOF.md. Only complex conjugation is used. The cubic Dirichlet characters modulo the primes l = 1 mod 3 dividing N, which obstruct Lemma D_3 (Section 5, Remark 1), are harmless here: complex conjugation inverts their values and does not change d mod l, so they are not fixed. In Lemma D_3 the relevant classes are fixed, because complex conjugation also inverts T.
2. Proposition 4 reduces the 3-part of the conjecture at a level N divisible by 9 to the statement that every pattern pat(F), F in A(N), is the pattern of a rational modular unit (then F in Q^x U(N) F_0(N)^{x 3} for all F in A(N), and the torsion statement follows as in the proof of Theorem 3). The Eichler-Shimura relation restricts the patterns: the proof of Lemma H of proofs/SELF_CONTAINED_PROOF.md applies to p = 3, 9 | N and primes l ∤ N, and shows that pat(F)_n depends only on the N-part of n. We have not proved the statement on patterns outside the family of Theorem 3.
3. the exact 3-primary checker, part (C6), verifies step (3) at the prime 3 exhaustively modulo 81 for v = 2, 3, and verifies with the multiplier system of eta (Dedekind sums, exact arithmetic) that f_b(gamma z) = e^{-2 pi i chi_b(gamma)/3} f_b(z) on samples of Gamma_0(9) and f_c(gamma z) = e^{-2 pi i phi_c(gamma)/3} f_c(z) on samples of Gamma_0(9) and Gamma_0(27).

## References

As in proofs/MAIN_PROOF.md and proofs/SELF_CONTAINED_PROOF.md.
