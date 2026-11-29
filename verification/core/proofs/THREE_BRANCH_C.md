# The 3-primary rational torsion of J_0(N) for N = M and N = 3M, M a product of primes congruent to 1 mod 3

## 0. Results

Throughout p = 3. N >= 1 is an integer, z the variable on the upper half plane H, q = e^{2 pi i z}.
X_0(N) is the modular curve over Q, Y_0(N) the complement of the cusps, J_0(N) the Jacobian.

- F_0(N): the function field of X_0(N) over Q (functions on H invariant under Gamma_0(N), meromorphic at the
  cusps, with q-expansion at infinity in Q((q))).
- U(N): the group of F in F_0(N)^x without zeros and poles on H (rational modular units).
- A(N): the group of F in F_0(N)^x with 3 | ord_z(F) for every z in H.
- A'(N): the group of F in F_0(N)^x whose divisor on Y_0(N) is 3 times a divisor.
- An elliptic point of order 3 of X_0(N) is a point x of Y_0(N) whose preimages in H have a stabiliser of
  order 3 in Gamma_0(N)/{±1}. A^j(N) is the group of F in A(N) such that the residue of ord_x(F) modulo 3 is
  the same for all elliptic points x of order 3 (no condition if there are none).
- C(N): the group of classes of rational cuspidal divisors of degree 0; C_N(Q): the rational points of the
  cuspidal subgroup of J_0(N).

Let Nc be the set of integers N = 3^v M with v in {0, 1} and M >= 1 a product of primes congruent to 1 mod 3
(any exponents; M = 1 allowed).

**Theorem C.** For every N in Nc,

    A^j(N) = Q^x * U(N) * j^Z * F_0(N)^{x 3}        and        A'(N) = Q^x * U(N) * F_0(N)^{x 3}.

**Corollary C1.** For every N in Nc and every k >= 1, a function F in F_0(N)^x whose divisor on Y_0(N) is
divisible by 3^k lies in Q^x U(N) F_0(N)^{x 3^k}; and

    J_0(N)(Q)_tors[3^infty] = C_N(Q)[3^infty] = C(N)[3^infty].

**Corollary C2.** Let N be in Nc. If P in J_0(N)(Q) and 3P is the class of a rational cuspidal divisor, then P
is the class of a rational cuspidal divisor.

Relation to known results. For 3 not dividing N, Corollary C1 is contained in Yoo's theorem [Yoo2, Thm 1.4]
(for squarefree N in Ohta's); the proof given here is independent of these works. For N = 3M with M > 1,
Yoo's theorem does not apply (for p = 3 and 3 | N it requires a prime divisor of N congruent to -1 mod 3).
Known before: N = 3l with l prime, unless l = 1 mod 9 and 3 is a cube modulo l [Yoo1]; and individual levels at
which the whole torsion group was computed, for instance N = 21 (Ligozat) and N = 57 (Box). New: N = 3l for
the primes excluded in [Yoo1] (first case l = 73, N = 219), and all N = 3M with M composite, M > 1 (apart from
such individual levels). The first levels not covered by a published theorem are N = 147, 219, 273; of these,
N = 147 is settled by a single point count (#J_0(147)(F_2) = 2^10 * 7^2 is prime to 3), and N = 219 is the
first level at which point counts do not decide. (N = 3: J_0(3) = 0.)

The only deep input is the unbounded-denominators theorem [CDT]. The method is that of the file

    [SELF_CONTAINED_SOURCE]  proofs/SELF_CONTAINED_PROOF.md   (accepted source sha256 e3d8c6cff2134093f651c947c0ecd5fa5479fababd8ddc3b0a47499bd24893d4; public copy hash in `verification/README.md`),

which treats the primes p >= 5. Two points are different for p = 3: the Galois descent of [SELF_CONTAINED_SOURCE, Lemmas 4.1,
4.2, D] (which needs a unit square s^2 != 1 modulo p) is replaced by a norm argument (Lemma N below) together
with complex conjugation (Lemma K); and elliptic points of order 3 are handled by the group A^j(N).

## 1. Inputs

We use the following parts of [SELF_CONTAINED_SOURCE] with p = 3. Each of them is proved there for an arbitrary prime p, or its
proof uses the assumption p >= 5 only at the place indicated, which is replaced below.

- §1.1 (conventions): the fields F_m, L_m = Qbar F_m; the left action q(f) = f∘gamma^{-1} of
  SL_2(Z/m)/{±1} on L_m; the action of G_Q on L_m through the Fourier coefficients; relation (1.1):
  sigma q sigma^{-1} = alpha_d^{-1} q alpha_d for eps(sigma) = d mod m, alpha_d = diag(1, d); (S1), (S2); lc.
- §1.2: (K), (CDT), (W), (H90), (ES), (MD), (Lig).
- Lemma 2.1 (unit part up_l) and Lemma 2.2 (a), (b), (d). (No assumption on p.)
- §2.2: patterns. For F in A(N), pat(F) = (e_n mod 3)_{n >= 1} where up_3(F) = prod (1 - q^n)^{e_n}; the
  operators B_r, U_r on Pat = prod_{n >= 1} F_3:  (B_r e)_n = e_{n/r} (0 if r does not divide n),
  (U_r e)_n = r e_{nr} + [r does not divide n] e_n.
- Lemma 2.3 (a), (b), (c) and Corollary 2.4 (depletion; there r != p). (No assumption on p: the proofs use
  only that a sum of orders divisible by p is divisible by p, and the product identities for unit parts.)
- Lemma 3.1 (p-th roots with bounded denominators). Its proof uses p >= 5 only through Lemma 2.2(c); with
  Lemma 2.2 below in place of [SELF_CONTAINED_SOURCE, Lemma 2.2(c)] it applies verbatim to p = 3 and g in A(N). (Checked line by
  line: part (a) uses that all orders of g on H are divisible by p; part (c) uses that the Weierstrass
  polynomials of g are p-th powers; part (d) uses [SELF_CONTAINED_SOURCE, Lemma 2.2(b)] and the bound p m_beta <= ord_z(g) <= mu;
  part (e) and the case r = 1 use nothing else. In the case of a prime r, the prime r = p = 3 is allowed and
  r need not divide N.)
- Step 0 of the proof of Lemma D: for a prime r | N, the group Gamma_0(N/r) is generated by
  Gamma' = Gamma_0(N/r) ∩ Gamma^0(r) and T = (1 1; 0 1); the index of Gamma' in Gamma_0(N/r) is r if r^2 | N
  and r + 1 if r || N.
- §4, first paragraph: the groups Gamma_0(M) and Gamma_0(M) ∩ Gamma^0(r) are diagonal-stable, and G_Q
  normalises their images in SL_2(Z/m)/{±1}.
- Lemma E(b): for u in U(M), pat(u)_n depends only on gcd(n, M), and pat(u)_n = 0 if M | n. (The proof is
  valid for every p.)

## 2. Elliptic points and the groups A, A', A^j

For z in H let e_z in {1, 2, 3} be the order of the stabiliser of z in Gamma_0(N)/{±1}; if z maps to x in
Y_0(N)(C), then ord_z(F) = e_z ord_x(F) for F in F_0(N)^x. So F is in A(N) if and only if 3 | ord_x(F) for
every point x of Y_0(N) that is not elliptic of order 3; and A'(N) ⊆ A^j(N) ⊆ A(N).

The elliptic points of order 3 are the points x of Y_0(N) with j(x) = 0 at which the map j: X_0(N) -> X(1) is
unramified; this description is algebraic, so the set of these points is stable under G_Q and makes sense
over every algebraically closed field of characteristic 0. Their number is [Shi, Prop. 1.43]

    nu_3(N) = 0 if 9 | N;   nu_3(N) = prod_{l | N} (1 + (-3/l)) otherwise,

with (-3/3) = 0, (-3/l) = 1 for l = 1 mod 3, (-3/l) = -1 for l = 2 mod 3. In particular nu_3(N) = 2^t >= 1
for N in Nc, where t is the number of prime divisors of M.

**Lemma 2.1.** (a) j lies in A^j(N), with ord_x(j) = 1 at every elliptic point x of order 3. Hence
A^j(N) = A'(N) * j^Z if nu_3(N) > 0.
(b) up_3(j) is a cube in 1 + qZ_3[[q]]; so pat(j) = 0.
(c) If r is a prime, F in A^j(N) and x is an elliptic point of order 3 of X_0(Nr) with image x' in X_0(N),
then x' is an elliptic point of order 3 and ord_x(F) = ord_{x'}(F). So A^j(N) ⊆ A^j(Nr), and A'(N) ⊆ A'(Nr).

*Proof.* (a) The function j has a zero of order 3 at every point of SL_2(Z) rho (rho = e^{2 pi i/3}) and no
other zero on H; so all its orders on H are divisible by 3, and at an elliptic point x of order 3, lying under
z with e_z = 3 and j(z) = 0, ord_x(j) = 3/3 = 1. If nu_3(N) > 0 and F is in A^j(N) with common residue k, then
F j^{-k} has order divisible by 3 at every point of Y_0(N).
(b) j = E_4^3/Delta = q^{-1} E_4(q)^3 / prod (1-q^n)^{24} with E_4 = 1 + 240 sum sigma_3(n) q^n in
1 + qZ[[q]]. So j is q^{-1} times an element of 1 + qZ[[q]]; in the decomposition of [SELF_CONTAINED_SOURCE, Lemma 2.1] over
Z_3 it has P_1 = P_2 = 1 and unit part (E_4 / prod (1-q^n)^8)^3.
(c) If z in H lies over x, its stabiliser in Gamma_0(Nr)/{±1} has order 3 and is contained in the stabiliser
in Gamma_0(N)/{±1}, which has order at most 3. So x' is elliptic of order 3, and
ord_x(F) = ord_z(F)/3 = ord_{x'}(F). □

**Lemma 2.2 (Weierstrass polynomials).** Let l be a prime and F in A(N). In the decomposition
F = c q^b (P_1/P_2) V of [SELF_CONTAINED_SOURCE, Lemma 2.1] over Z_l, the polynomials P_1, P_2 are cubes of distinguished
polynomials in Z_l[q].

*Proof.* Let beta be a root of P_1 P_2 in the punctured open unit disc D^* of C_l. By [SELF_CONTAINED_SOURCE, Lemma 2.2(b)]
there is a point x_beta of Y_0(N)(C_l) with ord_{q = beta}(f) = ord_{x_beta}(f) for all f, and
j(x_beta) = j(beta). Since j(q) = q^{-1}(1 + 744 q + ...) has integral coefficients, |j(beta)| = |beta|^{-1} > 1;
so j(x_beta) != 0 and x_beta is not an elliptic point of order 3. The divisor of F on Y_0(N) is defined over
Q, so its support consists of points algebraic over Q, and the order of F at a point that is not elliptic of
order 3 is divisible by 3 (this holds over C by the definition of A(N), hence over Qbar, hence over C_l).
So the multiplicity of beta, which is ± ord_{x_beta}(F), is divisible by 3. The polynomials
prod (q - beta)^{m_beta/3} are stable under Gal(Qbar_l/Q_l); so they lie in Z_l[q], and they are distinguished. □

**Lemma 2.3 (twist-norms and elliptic points).** Let r != 3 be a prime dividing N, N^b = lcm(N, r^2), and
F in A(N). Let F^(r)(z) = prod_{j mod r} F(z + j/r), which lies in A(N^b) by [SELF_CONTAINED_SOURCE, Lemma 2.3(b)]. If x is an
elliptic point of order 3 of X_0(N^b), with image x' in X_0(N), then

    ord_x(F^(r)) = ord_{x'}(F)   modulo 3.

Hence F in A^j(N) implies F^(r) in A^j(N^b), and F in A'(N) implies F^(r) in A'(N^b).

*Proof.* Let z_0 in H lie over x and let gamma = (a b; c d) in Gamma_0(N^b) generate the stabiliser of z_0
modulo ±1; so gamma has order 3 modulo ±1, a + d = ±1 and ad = 1 mod r (as r | c). Hence d^2 ∓ d + 1 = 0
mod r, and u := d/a = d^2 mod r satisfies u^3 = 1, u != 1 (if u = 1 then ∓d + 2 = 0 and 3 = 0 mod r). Put
tau_j = (1 j/r; 0 1) and F_j = F∘tau_j. By the computation in the proof of [SELF_CONTAINED_SOURCE, Lemma 2.3(b)], for j mod r
and j' = j u mod r the matrix tau_j gamma tau_{j'}^{-1} lies in Gamma_0(N); so F_j∘gamma = F_{j'}. As gamma
fixes z_0, ord_{z_0}(F_j) = ord_{z_0}(F_j∘gamma) = ord_{z_0}(F_{ju}). Multiplication by u on Z/r fixes 0 and
has orbits of length 3 on the non-zero classes. Therefore

    ord_{z_0}(F^(r)) = ord_{z_0}(F) + 3 * sum over the orbits O != {0} of ord_{z_0}(F_{j_O}),

and each term ord_{z_0}(F_j) = ord_{z_0 + j/r}(F) is divisible by 3 because F is in A(N). So
ord_{z_0}(F^(r)) = ord_{z_0}(F) modulo 9. The point z_0 has a stabiliser of order 3 in both groups (Lemma
2.1(c)); dividing by 3 gives the claim. The last sentence follows, using Lemma 2.1(c) for the orders of F at
the elliptic points of X_0(N^b). □

**Lemma 2.4 (elliptic points under z -> rz).** Let N be an integer not divisible by 9 and r a prime dividing N
with r = 1 mod 3, or r = 3. Let pi_2: X_0(N) -> X_0(N/r) be the map induced by z -> rz. Then every elliptic
point y of order 3 of X_0(N/r) is the image of an elliptic point x of order 3 of X_0(N), and for every such
pair and every f in F_0(N/r)^x, ord_x(f(rz)) = ord_y(f). Consequently, if g_1 is in F_0(N/r)^x and
g_1(rz) is in A^j(N), then g_1 is in A^j(N/r).

*Proof.* The degree of pi_2 is d = r if r^2 | N and d = r + 1 if r || N. Let y be an elliptic point of order 3
of X_0(N/r), under w in H. A point x in the fibre of y lies under some z with rz = w modulo Gamma_0(N/r); it is
elliptic of order 3 with ramification index 1, or not elliptic with ramification index 3 (local parameters at
x and y are (z - z_0)^{e_z} and (w - w_0)^3). So d = a_y + 3 b_y, where a_y is the number of elliptic points
in the fibre. If r = 1 mod 3 and r^2 | N: d = 1 mod 3, so a_y >= 1, and sum_y a_y <= nu_3(N) = nu_3(N/r); hence
a_y = 1 for all y. If r = 1 mod 3 and r || N: d = 2 mod 3, so a_y >= 2, and sum_y a_y <= nu_3(N) = 2 nu_3(N/r);
hence a_y = 2. If r = 3 (so 3 || N): d = 4, a_y >= 1, and nu_3(N) = nu_3(N/3); hence a_y = 1. In all cases
a_y >= 1, and at an elliptic point x over y the ramification index is 1, so ord_x(f(rz)) = ord_y(f).
For the last statement: for w in H, ord_w(g_1) = ord_{w/r}(g_1(rz)) is divisible by 3, so g_1 is in A(N/r);
and the residues of ord_y(g_1) modulo 3 at the elliptic points y are residues of g_1(rz) at elliptic points
of X_0(N), hence all equal. □

## 3. Cubes of congruence functions (the kernel lemma)

Let omega = e^{2 pi i/3}, T = (1 1; 0 1), S = (0 -1; 1 0), Lam = (1 0; 3 1), and

    gamma_2 = E_4/eta^8 = q^{-1/3} E_4(q)/prod (1-q^n)^8,      f_b(z) = (eta(z)/eta(3z))^4,      u_b = f_b^3.

So gamma_2^3 = j, and u_b = (eta(z)/eta(3z))^{12} lies in U(3) by (Lig) (r_1 = 12, r_3 = -12: sum 0;
sum delta r_delta = -24; sum (3/delta) r_delta = 24; prod delta^{r_delta} = 3^{-12}). Both gamma_2 and f_b
have rational Fourier coefficients in q^{1/3} and no zeros or poles on H except the zeros of gamma_2.

**Lemma 3.1 (two groups of characters).**
(a) Hom(SL_2(Z), mu_3) is cyclic of order 3; all its elements are trivial on Gamma(3). The function gamma_2
satisfies gamma_2∘gamma = theta_2(gamma) gamma_2 for gamma in SL_2(Z), with theta_2 a generator,
theta_2(T) = omega^{-1}.
(b) Gamma_0(3) is generated by T, Lam and -1. Hom(Gamma_0(3), mu_3) has order 9 and consists of the maps
gamma = (a b; c d) -> omega^{x chi_b(gamma) + y phi_c(gamma)}, x, y in F_3, where

    chi_b(gamma) = b/d mod 3,        phi_c(gamma) = (c/3)/a mod 3;

all of them are trivial on Gamma(9). The function f_b satisfies f_b∘gamma = theta_b(gamma) f_b for gamma in
Gamma_0(3), with theta_b in Hom(Gamma_0(3), mu_3), theta_b(T) = omega^{-1}, theta_b(Lam) = omega^{-1}.
(c) theta_2(Lam) = 1. So theta_2 restricted to Gamma_0(3) and theta_b form a basis of Hom(Gamma_0(3), mu_3)
over F_3.
(d) With iota(a b; c d) = (a, -b; -c, d): theta∘iota = theta^{-1} for every theta in Hom(SL_2(Z), mu_3) and
every theta in Hom(Gamma_0(3), mu_3).

*Proof.* (a) SL_2(Z) is generated by S and T, and S^4 = 1; so a homomorphism to mu_3 is trivial on S and is
determined by its value on T: there are at most 3. The group SL_2(F_3) has order 24 and a normal Sylow
2-subgroup with quotient of order 3; composing reduction modulo 3 with this quotient gives a homomorphism of
SL_2(Z) onto a group of order 3, trivial on Gamma(3). So Hom(SL_2(Z), mu_3) has order 3 and its elements are
trivial on Gamma(3). The function gamma_2 has no poles and its cube j is SL_2(Z)-invariant; so
gamma_2∘gamma/gamma_2 is a holomorphic function with cube 1 wherever gamma_2 != 0, hence a constant
theta_2(gamma) in mu_3, and theta_2 is a homomorphism. From the q-expansion, theta_2(T) = omega^{-1} != 1.

(b) Generation: let gamma = (a b; c d) in Gamma_0(3). Then a != 0 (if a = 0 then bc = -1 and 3 does not
divide c). If c = 0, gamma = ± T^k. If c != 0, multiply on the left by a power of T to get |a| <= |c|/2
(the lower row is unchanged), and then by a power of Lam, which replaces c by c + 3sa, to get
|c'| <= 3|a|/2 <= 3|c|/4 < |c|. By induction on |c|, gamma is a word in T, Lam, -1. So a homomorphism to mu_3
(trivial on -1) is determined by its values on T and Lam: there are at most 9.
chi_b and phi_c are homomorphisms Gamma_0(3) -> Z/3: for gamma'' = gamma gamma' we have 3 | c, c', so
ad = 1 mod 3, a = d mod 3 (as d^2 = 1 mod 3), d'' = d d' and a'' = a a' mod 3, and
b''/d'' = (a b' + b d')/(d d') = b'/d' + b/d,   (c''/3)/a'' = ((c/3) a' + d (c'/3))/(a a') = (c/3)/a + (c'/3)/a'
modulo 3. They depend only on gamma modulo 9, and chi_b(T) = 1, chi_b(Lam) = 0, phi_c(T) = 0, phi_c(Lam) = 1.
So the 9 maps omega^{x chi_b + y phi_c} are distinct, and they are all the homomorphisms.
f_b has no zeros or poles on H and f_b^3 = u_b is Gamma_0(3)-invariant; so f_b∘gamma = theta_b(gamma) f_b with
theta_b a homomorphism to mu_3. From eta(z+1) = e^{2 pi i/24} eta(z): f_b(z+1) = omega^{-1} f_b(z). From
eta(-1/z) = (z/i)^{1/2} eta(z): f_b(W z) = 9/f_b(z) for W z = -1/(3z). As Lam z = z/(3z+1) = W(W z - 1):
f_b(Lam z) = 9/f_b(W z - 1) = 9/(omega f_b(W z)) = omega^{-1} f_b(z).

(c) Lam is in Gamma(3). The pairs of exponents (value at T, value at Lam) are (-1, 0) for theta_2 and
(-1, -1) for theta_b; they are linearly independent over F_3.

(d) iota is an automorphism of SL_2(Z) (conjugation by diag(1, -1)) preserving Gamma_0(3), with
iota(T) = T^{-1}, iota(S) = S^{-1}, iota(Lam) = Lam^{-1}. So theta∘iota and theta^{-1} are homomorphisms that
agree on generators. □

By Lemma 3.1 and their q-expansions, gamma_2 lies in F_3 and f_b in F_9 (notation of [SELF_CONTAINED_SOURCE, §1.1]); so both lie
in L_m whenever 9 | m.

**Lemma K (kernel lemma).** Let N be an integer not divisible by 9. Let F in F_0(N)^x and suppose that
F = G^3, where G is a modular function for some Gamma(m_1), meromorphic at the cusps, whose expansion at
infinity has algebraic coefficients. Then

    F = c * u_b^i * j^k * h^3      with c in Q^x, h in F_0(N)^x, i, k in {0, 1, 2}, and i = 0 if 3 does not divide N.

*Proof.* Let m be a common multiple of m_1, 9 and N, L = L_m; then G is in L ([SELF_CONTAINED_SOURCE, §1.1(a)]). For gamma in
Gamma_0(N) the function G∘gamma is in L and (G∘gamma)^3 = F∘gamma = F = G^3; so G∘gamma = theta(gamma) G with
theta(gamma) in mu_3. theta is a homomorphism Gamma_0(N) -> mu_3, trivial on Gamma(m) and on -1.

(1) Complex conjugation. Let sigma be the complex conjugation, acting on L through the coefficients. As F
has rational coefficients, sigma(G)^3 = F, so sigma(G) = zeta G with zeta in mu_3. Let q be the class of
gamma^{-1} in SL_2(Z/m)/{±1}; then q(G) = G∘gamma = theta(gamma) G. By (1.1) with d = -1,
sigma q sigma^{-1} is the class of alpha_{-1}^{-1} gamma^{-1} alpha_{-1} = iota(gamma)^{-1}. Apply sigma to
q(G) = theta(gamma) G: the left side becomes (sigma q sigma^{-1})(sigma G) = zeta G∘iota(gamma)
= zeta theta(iota(gamma)) G, the right side theta(gamma)^{-1} zeta G. Hence

    theta∘iota = theta^{-1}.        (3.1)

(2) The homomorphisms Gamma_0(N) -> mu_3 that are trivial on Gamma(m). The image of Gamma_0(N) in SL_2(Z/m)
is the product over the primes l | m of the groups G_l = {c = 0 mod l^{ord_l N}} in SL_2(Z/l^{e_l}),
l^{e_l} || m (Chinese remainder theorem and surjectivity of SL_2(Z) -> SL_2(Z/m)). So theta is a product of
homomorphisms theta_l: G_l -> mu_3, and (3.1) holds for each theta_l, because iota preserves each factor.
- l != 3 and l does not divide N: G_l = SL_2(Z/l^e). The kernel of reduction to SL_2(F_l) is an l-group, and
  SL_2(F_l) has no quotient of order 3 (it is perfect for l >= 5, and SL_2(F_2) = S_3). So theta_l = 1.
- l | N, l != 3: the kernel of G_l -> (Z/l)^x, gamma -> d mod l, is an l-group. So theta_l(gamma) =
  chi(d mod l) for a character chi of (Z/l)^x. Then theta_l∘iota = theta_l, and (3.1) gives theta_l^2 = 1;
  so theta_l = 1.
- l = 3, 3 not dividing N: G_3 = SL_2(Z/3^e) is a quotient of SL_2(Z); by Lemma 3.1(a), theta_3 = theta_2^k
  for some k in {0, 1, 2}. Put i = 0.
- l = 3, 3 || N: G_3 is the image of Gamma_0(3); by Lemma 3.1(b), (c), theta_3 = theta_2^k theta_b^i for some
  i, k in {0, 1, 2} (as homomorphisms of Gamma_0(3), evaluated on the reduction modulo 3^e).
So theta(gamma) = theta_2(gamma)^k theta_b(gamma)^i for all gamma in Gamma_0(N) (for 3 || N note
Gamma_0(N) ⊆ Gamma_0(3)).

(3) Conclusion. Put k_0 = G gamma_2^{-k} f_b^{-i}. It lies in L and is invariant under Gamma_0(N); so k_0 is
in Qbar F_0(N) by (S2). Its cube F j^{-k} u_b^{-i} has rational coefficients. Put h = k_0/lc(k_0). Then
h^3 = k_0^3/lc(k_0^3) has rational coefficients and h has leading coefficient 1; for tau in G_Q,
tau(h)^3 = h^3 and lc(tau h) = 1, so tau(h) = h. Thus h is in F_0(N) by (S2), and
F = lc(k_0^3) u_b^i j^k h^3 with lc(k_0^3) in Q^x. □

Remark. For 9 | N the analogous statement is [THREE_PRIMARY_SOURCE, Proposition 4] (with u_b, u_c in place of u_b, j); it is
not used in this file. ([THREE_PRIMARY_SOURCE] is the file proofs/THREE_PRIMARY_PROOF.md of this public proof collection; hash in Section 11.)

## 4. Norm descent

**Lemma N (descent along z -> rz).** Let r be a prime dividing N (r = 3 allowed) and let d be the index of
Gamma' = Gamma_0(N/r) ∩ Gamma^0(r) in Gamma_0(N/r); so d = r if r^2 | N and d = r + 1 if r || N. Assume that 3
does not divide d. Let g in A(N) with

    up_3(g) = V_0(q^r) * H(q)^3,     V_0, H in 1 + qZ_3[[q]]        (4.1)

(for instance: pat(g) is supported on the multiples of r). Then there are g_1 in A(N/r) and a modular function
h_2 for a congruence subgroup, meromorphic at the cusps, with algebraic Fourier coefficients, such that

    g(z) = g_1(rz) * h_2(z)^3.

If moreover 9 does not divide N, then g(z) = c * u_b^i * j^k * g_1(rz) * h(z)^3 with c in Q^x, h in F_0(N)^x,
i, k in {0, 1, 2}, and i = 0 if 3 does not divide N.

*Proof.* Put g'(z) = g(z/r). It is invariant under Gamma' = delta Gamma_0(N) delta^{-1} (delta = diag(r, 1)),
meromorphic at the cusps, with expansion at infinity in Q((q^{1/r})). By [SELF_CONTAINED_SOURCE, Lemma 3.1] (see §1), there is a
modular function G for some Gamma(m_1), with algebraic coefficients, such that g(z + 1/r)/g(z) = G(z)^3. So
g'(z+1)/g'(z) = G(z/r)^3. Choose m divisible by rN, by 3 and by r m_1, and L = L_m; then g' and z -> G(z/r) lie
in L. Let Q' ⊆ Q be the images of Gamma' ⊆ Gamma_0(N/r) in SL_2(Z/m)/{±1}.

(1) For every q in Q, q(g')/g' is in L^{x 3}. Indeed the set of q in Q with this property is a subgroup
(q_1 q_2(g')/g' = q_1(q_2(g')/g') * q_1(g')/g'); it contains Q' (which fixes g') and the class of T
(T(g')/g' = g'(z-1)/g'(z) is the inverse of a translate of G(z/r)^3); and Q is generated by Q' and T
([SELF_CONTAINED_SOURCE, Lemma D, Step 0]).

(2) The norm. Let q_1, ..., q_d be representatives of the left cosets of Q' in Q; q_i(g') depends only on the
coset. Put n(z) = prod_i q_i(g'). It is fixed by Q, so it lies in Qbar F_0(N/r). It is fixed by G_Q: for
sigma in G_Q, sigma(g') = g' and sigma(q_i(g')) = (sigma q_i sigma^{-1})(g'); conjugation by sigma preserves Q
and Q' ([SELF_CONTAINED_SOURCE, §4]) and so permutes the cosets. Hence n is in F_0(N/r) by (S2). By (1), q_i(g') = g' k_i^3 with
k_i in L^x; so n = g'^d * (prod k_i)^3.

(3) Since 3 does not divide d, choose integers a, b with ad + 3b = 1. Then
g' = (g'^d)^a (g'^b)^3 = n^a * ((prod k_i)^{-a} g'^b)^3. Put g_1 = n^a in F_0(N/r)^x and
k_2 = (prod k_i)^{-a} g'^b in L^x; so g' = g_1 k_2^3. For w in H,
ord_w(g_1) = ord_w(g') - 3 ord_w(k_2) = ord_{w/r}(g) - 3 ord_w(k_2) is divisible by 3; so g_1 is in A(N/r).
Put h_2(z) = k_2(rz); it is invariant under Gamma(mr), meromorphic at the cusps, with algebraic coefficients,
and g(z) = g'(rz) = g_1(rz) h_2(z)^3.

(4) If 9 does not divide N, apply Lemma K to F = g(z)/g_1(rz) = h_2^3, which lies in F_0(N)^x. □

Remarks. (1) The proof of the first statement uses the prime 3 only through [SELF_CONTAINED_SOURCE, Lemma 3.1] and the
coprimality of d and 3; it holds for every prime p not dividing d, with A(N) defined by p.
(2) For p = 3 and r = 3, 9 | N, the index is 3 and the statement fails ([SELF_CONTAINED_SOURCE, Remark 4.3]).

## 5. The Hecke relation

**Lemma H'.** Let F be in A^j(N) and l a prime not dividing N (l = 3 allowed). Then pat(F)_{nl} = pat(F)_n
for all n >= 1. Hence pat(F)_n depends only on the largest divisor of n all of whose prime factors divide N.

*Proof.* By Lemma 2.1(a), (b) we may replace F by F j^{-k} and assume that F is in A'(N): div(F) = 3D + E with
D a divisor on Y_0(N) and E cuspidal, both defined over Q. From here the proof of [SELF_CONTAINED_SOURCE, Lemma H] applies with
p = 3: its step (1) starts from this decomposition of div(F); steps (2), (3) do not involve p; step (4) uses
that reduction modulo l is injective on 3-power torsion of J_0(N)(Q), which holds for l != 3 because the order
is prime to l, and for l = 3 because 3 is odd; step (5) gives, with e = pat(F),
e_{n/l} + l e_{nl} + [l does not divide n] e_n = (l + 1) e_n in F_3 for all n, and the relation
e_{nl} = e_n follows as there (for l = 3 the relation reads e_{n/3} = e_n for 3 | n). □

## 6. Patterns of units

**Lemma E'.** (a) Let M_0 >= 1 be a product of primes congruent to 1 mod 3, and M = M_0 or M = 3 M_0. Let eps
be a function from the set of divisors of M to F_3 with eps(M) = 0 and, if M = 3 M_0, eps(M_0) = 0. Then there
is u in U(M) with pat(u)_n = eps(gcd(n, M)) for all n.
(b) Let r' be a prime congruent to 1 mod 3, L an integer divisible by r', L_0 the largest divisor of L prime
to r', and eps_0 any function from the set of divisors of L_0 to F_3. Then there is u in U(L) with
pat(u)_n = eps_0(gcd(n, L_0)) if r' does not divide n, and pat(u)_n = 0 if r' | n.

*Proof.* (a) Let rho_delta in F_3 (delta | M) with sum_{delta | d} rho_delta = eps(d) for all d | M (Moebius
inversion). Choose integers r_delta, delta != M, with r_delta = rho_delta mod 3 and 8 | r_delta, and put
r_M = - sum_{delta != M} r_delta; then 8 | r_M and r_M = rho_M mod 3, because sum rho_delta = eps(M) = 0.
Conditions of (Lig) at level M: sum r_delta = 0; prod delta^{r_delta} is a square (all r_delta are even);
sum delta r_delta and sum (M/delta) r_delta are divisible by 8, and modulo 3 they are
- for M = M_0: both congruent to sum r_delta = 0, because delta = M/delta = 1 mod 3;
- for M = 3 M_0: sum delta r_delta = sum_{delta | M_0} r_delta = eps(M_0) = 0, and
  sum (M/delta) r_delta = sum_{delta' | M_0} r_{3 delta'} = eps(M) - eps(M_0) = 0.
So u = prod eta(delta z)^{r_delta} is in F_0(M); it has no zeros or poles on H, and u = q^b prod (1-q^n)^{s_n}
with s_n = sum_{delta | gcd(n, M)} r_delta = eps(gcd(n, M)) mod 3.

(b) Let rho_delta in F_3 (delta | L_0) with sum_{delta | d} rho_delta = eps_0(d) for d | L_0, choose integers
r_delta = rho_delta mod 3 with 8 | r_delta, and put

    u = prod_{delta | L_0} ( eta(delta z)/eta(r' delta z) )^{r_delta}.

All delta and r' delta divide L. Conditions of (Lig) at level L: the sum of the exponents is 0;
sum delta (1 - r') r_delta and sum (L/(r' delta)) (r' - 1) r_delta are divisible by 24 (8 | r_delta and
3 | r' - 1); prod (r')^{-r_delta} is a square. So u is in U(L). The exponent of 1 - q^n in u is
sum_{delta | L_0, delta | n} r_delta - sum_{delta | L_0, r' delta | n} r_delta; if r' does not divide n the
second sum is empty and the first is eps_0(gcd(n, L_0)) mod 3; if r' | n the two sums are equal. □

## 7. The induction

For a prime r != 3 define lambda_r(0) = 1, lambda_r(1) = -1/r, lambda_r(j) = 0 for j >= 2 (in F_3). If
e in Pat is killed by U_r, then e_{k r^j} = lambda_r(j) e_k for every k prime to r ([SELF_CONTAINED_SOURCE, §7]).

For N' in Nc and a finite set I of primes congruent to 1 mod 3 not dividing N', let Lev(I; N') be the set of
integers L = N' prod_{r in I} r^{w_r} with all w_r >= 2. Note Lev(I; N') ⊆ Nc. Call y in A^j(L) I-depleted if
U_r pat(y) = 0 for every r in I.

**Proposition 7.1.** For every N' in Nc the following statement S(N') holds:

    for every finite set I of primes = 1 mod 3 not dividing N', every L in Lev(I; N')
    and every I-depleted y in A^j(L):    y is in Q^x U(L) j^Z F_0(L)^{x 3}.

*Proof.* Induction on N' (within Nc). Let I, L, y be as in S(N') and e = pat(y).

Two general remarks. (R1) If L is in Nc, L' is a divisor of L, f in F_0(L')^x is in Q^x U(L') j^Z F_0(L')^{x 3},
and s is a positive integer with s L' | L, then f(sz) is in Q^x U(L) j^Z F_0(L)^{x 3}. Indeed pull-back by
z -> sz maps U(L') into U(L) and F_0(L') into F_0(L); and j(sz) = gamma_2(sz)^3 is the cube of a modular
function for a congruence subgroup with rational coefficients, so j(sz) is in Q^x u_b^Z j^Z F_0(L)^{x 3} by
Lemma K (u_b occurs only if 3 | L, and then u_b is in U(3) ⊆ U(L)).
(R2) If f in A(L) has pat(f) = 0, then f is in Q^x U(L) j^Z F_0(L)^{x 3}. Indeed (4.1) holds with r = 1, so by
[SELF_CONTAINED_SOURCE, Lemma 3.1, case r = 1] f = G^3 with G a modular function for a congruence subgroup with algebraic
coefficients; apply Lemma K.

Step 1: N' = 1. If I is empty, L = 1 and y is in Q(j): y = c prod (j - a_i)^{n_i} over Qbar, with conjugate
a_i having equal exponents. For a_i != 0 the function j - a_i has a zero of order 1 or 2 at the points of H
above it, so 3 | n_i; hence y is in Q^x j^Z Q(j)^{x 3}. Let I be non-empty and M = prod_{r in I} r^2. By Lemma
H' (for the level L and all primes l not in I, including l = 3) and I-depletion,
e_n = e_1 prod_{r in I} lambda_r(ord_r n). This is eps(gcd(n, M)) for the function
eps(d) = e_1 prod lambda_r(ord_r d) on the divisors of M, and eps(M) = 0. By Lemma E'(a) (case M = M_0) there
is u in U(M) ⊆ U(L) with pat(u) = e. By (R2), y/u is in Q^x U(L) j^Z F_0(L)^{x 3}; so is y.

Step 2: N' = 3. If I is empty, L = 3. The curve X_0(3) has genus 0, two cusps (both rational) and
nu_3(3) = 1 elliptic point x_0 of order 3, which is therefore rational; u_b has divisor (0) - (infinity)
(its order at infinity is 12(1 - 3)/24 = -1), so F_0(3) = Q(u_b) and x_0 is the zero of u_b - t_0 for some
t_0 in Q^x. A function f in Q(u_b)^x lies in A(3) if and only if every irreducible factor other than u_b
and u_b - t_0 occurs with exponent divisible by 3; so A(3) = Q^x u_b^Z (u_b - t_0)^Z F_0(3)^{x 3}. The
function (u_b - t_0)/j has order 0 at x_0 (Lemma 2.1(a)) and lies in A(3); so it is in Q^x u_b^Z F_0(3)^{x 3}.
Hence A(3) = Q^x u_b^Z j^Z F_0(3)^{x 3}.
Let I be non-empty, M_0 = prod_{r in I} r^2, M = 3 M_0. By Lemma H' and I-depletion, for n prime to 3:
e_n = e_1 prod_{r in I} lambda_r(ord_r n). Define eps on the divisors of M by eps(d) = e_1 prod lambda_r(ord_r d)
if 3 does not divide d, and eps(d) = 0 if 3 | d. Then eps(M) = 0 and eps(M_0) = e_1 prod lambda_r(2) = 0. By
Lemma E'(a) there is u in U(M) ⊆ U(L) with pat(u)_n = [3 does not divide n] e_n. Then g = y/u is in A^j(L)
and pat(g) is supported on the multiples of 3. By Lemma N with r = 3 (3 || L, index 4):

    g(z) = c u_b^i j^k g_1(3z) h(z)^3,    g_1 in A(L/3).

As g, u_b, j, h^3 are in A^j(L), so is g_1(3z); by Lemma 2.4, g_1 is in A^j(L/3). Since pat(u_b) = pat(j) = 0
(for u_b: its product exponents are 12 and 0), pat(g) = B_3 pat(g_1) by [SELF_CONTAINED_SOURCE, Lemma 2.3(a)]. For r in I:
(U_r pat(u))_n = r pat(u)_{nr} + [r does not divide n] pat(u)_n = [3 does not divide n] (U_r e)_n = 0, so
U_r pat(g) = 0; as B_3 is injective and commutes with U_r, g_1 is I-depleted. Now L/3 is in Lev(I; 1), and
S(1) (Step 1) gives g_1 in Q^x U(L/3) j^Z F_0(L/3)^{x 3}. By (R1) (s = 3), g_1(3z) is in
Q^x U(L) j^Z F_0(L)^{x 3}; so is y = u g.

Step 3: N' is divisible by a prime r' = 1 mod 3. Let v' = ord_{r'}(N'), N'' = N'/r'^{v'}, I' = I ∪ {r'},
L_0 = L/r'^{v'} (the largest divisor of L prime to r'). Note N'' and N'/r' are in Nc and smaller than N'.

(a) Depletion. Let y^b = y * (y^(r'))^{-1} (this is [SELF_CONTAINED_SOURCE, Corollary 2.4] with m = 1; note r' = 1 mod 3). It
lies in A(L^b), L^b = lcm(L, r'^2), and L^b is in Lev(I'; N''). By Lemma 2.3 and Lemma 2.1(c), y^b is in
A^j(L^b). By [SELF_CONTAINED_SOURCE, Corollary 2.4], pat(y^b) = (1 - B_{r'} U_{r'}) e is killed by U_{r'}, it agrees with e on
the n prime to r', and it is killed by U_r for r in I (U_r commutes with B_{r'} and U_{r'}). So y^b is
I'-depleted, and S(N'') gives y^b in Q^x U(L^b) j^Z F_0(L^b)^{x 3}.

(b) By (a), Lemma E(b) of [SELF_CONTAINED_SOURCE] and pat(j) = 0, pat(y^b)_n depends only on gcd(n, L^b). For n prime to r' we
have gcd(n, L^b) = gcd(n, L_0) =: d, and e_n = pat(y^b)_n = pat(y^b)_d = e_d. So e_n = eps_0(gcd(n, L_0)) for
all n prime to r', where eps_0(d) = e_d for d | L_0. By Lemma E'(b) there is u in U(L) with
pat(u)_n = [r' does not divide n] e_n.

(c) g = y/u is in A^j(L), and pat(g) is supported on the multiples of r'. By Lemma N with r = r' (the index
is r' or r' + 1, which is 1 or 2 mod 3):

    g(z) = c u_b^i j^k g_1(r'z) h(z)^3,    g_1 in A(L/r').

As in Step 2, g_1(r'z) is in A^j(L), so g_1 is in A^j(L/r') by Lemma 2.4; pat(g) = B_{r'} pat(g_1); and for
r in I, (U_r pat(u))_n = [r' does not divide n] (U_r e)_n = 0, so g_1 is I-depleted. As L/r' is in
Lev(I; N'/r'), S(N'/r') gives g_1 in Q^x U(L/r') j^Z F_0(L/r')^{x 3}. By (R1) (s = r'), g_1(r'z) is in
Q^x U(L) j^Z F_0(L)^{x 3}; so is y = u g. □

## 8. Proofs of the theorem and the corollaries

*Theorem C.* The first equality is S(N) with I empty and L = N (the inclusion ⊇ holds because U(N), j and
cubes are in A^j(N)). For the second, let F be in A'(N) ⊆ A^j(N): F = c u j^k h^3. As N is in Nc there is an
elliptic point x of order 3; comparing orders at x gives 0 = k modulo 3 (ord_x(u) = 0, ord_x(j) = 1). So
F = c u (j^{k/3} h)^3. □

*Corollary C1.* Induction on k; k = 1 is Theorem C. Let k >= 2 and div(F) = 3^k D + E with E cuspidal. By the
case k - 1, F = c u G^{3^{k-1}} with u in U(N), G in F_0(N)^x; then the divisor of G on Y_0(N) is 3D, so
G = c' u' h^3 by Theorem C, and F = c c'^{3^{k-1}} u u'^{3^{k-1}} h^{3^k}. Now let P in J_0(N)(Q)[3^k],
P = [D] with D a rational divisor of degree 0, and F in F_0(N)^x with div(F) = 3^k D (by (K)). Then
F = c u h^{3^k}, and D - div(h) = div(u)/3^k is a rational cuspidal divisor of degree 0 representing P. So
J_0(N)(Q)[3^infty] ⊆ C(N); the inclusions C(N) ⊆ C_N(Q) ⊆ J_0(N)(Q)_tors (Manin-Drinfeld) give the rest. □

*Corollary C2.* Let P = [D] and 3D - E = div(F) with E rational cuspidal of degree 0. Then F is in A'(N),
F = c u h^3, and 3(D - div(h)) = E + div(u); so D - div(h) is a rational cuspidal divisor representing P. □

## 9. Remarks

1. Where the hypothesis on N is used. (i) Lemma N needs the index r or r + 1 prime to 3: this excludes the
primes r = 2 mod 3 with r || N and r = 3 with 9 | N. (ii) Lemma E' needs r' = 1 mod 3 (so that the conditions
of (Lig) modulo 3 are empty or follow from eps(M_0) = 0); for primes = 2 mod 3 the patterns of A(N) need not
be patterns of units of U(N) with trivial character (the functions (eta(z)/eta(lz))^8, l = 2 mod 3, have a
character of order 3).
2. No Hecke algebra, no Eisenstein ideal and no earlier result on rational torsion is used. For N = M the
statement is a special case of Yoo's theorem; the proof above is independent of it.
3. The point counts #J_0(N)(F_l) do not detect the result at the first new prime case: for N = 219 the
minimum over 8 primes l of ord_3 #J_0(219)(F_l) is 3, while ord_3 #C(219) = 2
(screening log `screen_p3_3M.log` of the accepted source; at N = 147 point counts do decide). This is the situation excluded in [Yoo1] (73 = 1 mod 9 and 3 is a cube
modulo 73). The plus Eisenstein kernel in integral homology is sharp there (Section 10).

## 10. Exact checks

Both checkers use the Python standard library only, exact arithmetic, no assert, fail closed, and give
identical output under "python3 -I" and "python3 -I -O". They do not replace any step of the proof.

- the 3-primary checker: the finite facts used in Sections 2-7.
  (K1)-(K3) Lemma 3.1(b),(d): chi_b and phi_c are homomorphisms on the image of Gamma_0(3) modulo 9,
  anti-invariant under iota; the image of Gamma_0(3) modulo 9 and modulo 27 has exactly 9 homomorphisms to
  Z/3 and SL_2(Z/9) has 3; the reduction algorithm for Gamma_0(3) = <T, Lam, -1>.
  (K4) Lemma 3.1(a)-(c): the characters of f_b and gamma_2 on Gamma_0(3), from the transformation formula
  of eta with Dedekind sums.
  (K5) Lemma K, step (2): the Borel subgroups modulo 7, 13, 49 have 3 homomorphisms to Z/3, all
  iota-invariant; SL_2(Z/8), SL_2(F_5) and the Borel subgroup modulo 11 have none.
  (E1)-(E3) Lemma E' and u_b: Ligozat's conditions and the patterns, for 4858 + 1020 cases.
  (P1) the pattern-operator identities of Section 7.
  (V1) nu_3(N) by direct count for N <= 3000 and the fibre arithmetic of Lemma 2.4.
  (G1) the matrix identities of Lemma 2.3.
  (J1) j u_b^3 = (u_b + 27)(u_b + 243)^3 on X_0(3).
- the 3-primary kernel checker (with the Eisenstein-kernel helper, a patched copy of the shared module
  check_eisenstein_plus.py in which Manin symbols fixed by R are set to 0): a consequence test independent of
  the proof. Rational 3-power torsion lies in the group E+(N) of elements of
  H_1(X_0(N), Z_(3)) ⊗ Q_3/Z_3 that are fixed by complex conjugation and killed by T_l - l - 1 for 6 primes l.
  The checker computes E+(N) exactly and finds E+(N) isomorphic to C(N)[3^infty] for all 78 levels
  N = 3M <= 1000 and N = M <= 333, M > 1 a product of primes = 1 mod 3. At these levels Corollary C1 is
  therefore proved by the computation alone. The 39 levels N = 3M are
  21, 39, 57, 93, 111, 129, 147, 183, 201, 219, 237, 273, 291, 309, 327, 381, 399, 417, 453, 471, 489, 507,
  543, 579, 597, 633, 651, 669, 687, 723, 741, 777, 813, 831, 849, 903, 921, 939, 993; the 3-part of C(N) is
  non-trivial at 16 of them (for instance (Z/3)^2 at 219, 273, 381; (Z/27)^2 at 489). The patched module is
  validated at 11 prime levels with elliptic points of order 3 against Mazur's theorem. Negative controls:
  T_l - l in place of T_l - l - 1, and a planted inflation of ord_3 #C(N) at N = 19, 57, 219. The minus
  kernel is printed as well; it agrees with the plus kernel at all 78 levels, so the result does not depend
  on the sign convention for complex conjugation.
  The group C(N) is computed as (rational cuspidal divisors of degree 0) modulo (divisors of eta quotients
  satisfying Ligozat's conditions). This is the true C(N): every rational modular unit is a constant times an
  eta quotient with integral exponents (proofs/THREE_BRANCH_D.md, Remark 5.1; [Yoo3, Thm 3.6]), and Ligozat's
  conditions are necessary and sufficient for an eta quotient to lie in F_0(N) [Lig, §3.2].
  The helper modules are `verification/core/checkers/j0_three_c/refs/shared/check_cuspidal.py` (with math.isqrt in place of a floating-point
  square root) and `check_pointcounts.py` (unchanged from the shared source).

Not covered by any checker: the use of (CDT) in [SELF_CONTAINED_SOURCE, Lemma 3.1], Lemma K, Lemma N, Lemma H' and the
induction of Section 7.

## 11. References

- [SELF_CONTAINED_SOURCE] proofs/SELF_CONTAINED_PROOF.md (accepted source sha256 e3d8c6cff2134093f651c947c0ecd5fa5479fababd8ddc3b0a47499bd24893d4; public copy hash in `verification/README.md`); [THREE_PRIMARY_SOURCE] proofs/THREE_PRIMARY_PROOF.md
  (accepted source sha256 1432a68f76b519070b7d5f92db62ea8255fe30f46f50332dacb432cd41bef2d2; public copy hash in `verification/README.md`).
- [CDT] F. Calegari, V. Dimitrov, Y. Tang, The unbounded denominators conjecture, J. Amer. Math. Soc. 38
  (2025), 627-702.
- [Lig] G. Ligozat, Courbes modulaires de genre 1, Bull. Soc. Math. France Mem. 43 (1975).
- [Shi] G. Shimura, Introduction to the arithmetic theory of automorphic functions, Princeton, 1971.
- [Yoo1] H. Yoo, Rational torsion points on Jacobians of modular curves, Acta Arith. 172 (2016), 299-304.
- [Yoo2] H. Yoo, The rational torsion subgroup of J_0(N), Adv. Math. 426 (2023); arXiv:2106.01020.
- [Yoo3] H. Yoo, The rational cuspidal divisor class group of X_0(N), arXiv:1908.06411.
- [Box] J. Box, Quadratic points on modular curves with infinite Mordell-Weil group, Math. Comp. 90 (2021).

