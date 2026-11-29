# Report 30: audit of the revision v1 → v2 (J_0 part and general framework)

## 0. Overall verdict

**ACCEPT.**
- Every report 27 item is fixed, including the three referee items that v1 had not carried over.
- The one declined cosmetic item (renaming the letters s, d in Section 10) is acceptable.
- All new mathematical text is correct. Every use of the corrected Corollary 4.5 satisfies its new hypothesis.
- No hunk changes mathematics without a report 27 (or report 28, outside this scope) item behind it.
- Numbering is stable except for the new Remark 4.6, which is the last item of Section 4.
- The build is clean.
- No fix is required. Section 8 lists six optional fixes.

## 1. Hash check

`sha256sum -c SHA256SUMS` inside the v2 package: all 21 entries OK.

| file | sha256 | matches |
|---|---|---|
| SHA256SUMS | d6e5843b136f97c6376917f13b52319c809d76996bbc2455d22444e16e4afc19 | expected |
| v2 main tex | b0e7f8eaa97b83c263ca720efe1fcb7dd3cf84819737e8d20cb834e57961e053 | expected |
| v1 main tex | 8d3adfef735262cb67682bd6dc6655a04f2759ee62dbfffcba173769822d4f59 | expected (the public source package still passes `sha256sum -c`, 20 OK) |
| report 27 | 1633156a4682eff16688f76b4023403dcd649a0be404681c779c609145b4856a | the value in the v2 review record |
| DIFF_v1_v2.patch | 0a4977dfc255f54991d7d378bf5e1747038aa88a2d510b15902d320082821ef9 | my regenerated `diff -u` of all .tex files (the regenerated diff) is byte-identical |

- sec_final.tex is unchanged from v1.
- Sources recomputed, all matching the v2 review record §3:
  - [SELF_CONTAINED_SOURCE] e3d8c6cf…, [THREE_PRIMARY_SOURCE] 1432a68f…
  - [C] db84e0e8…, [D] 2a2458cb…
  - [G] v2 9ee31461…, [O] v4 05359c7e…
  - [E] cb4e6a9e…, [F] f640022c…
  - [M1] 18bd1615…
- Referee reports used:
  - [reports 08–09] rev1 672f5542…
  - [reports 05–06] rev1 1573ad4d…
  - [reports 01–02] rev1 and rev2

## 2. [report 27] items

Line numbers are those of the v2 files.

### 2.1 Must-fix and minor items

| item | v2 location | verdict | note |
|---|---|---|---|
| M-1 | sec_roots:138–150 (Cor. 4.5), 152–160 (Rem. 4.6) | FIXED | The second statement now assumes that g∘γ/g is constant on Γ, and the proof uses this exactly where needed. Remark 4.6 is correct (§3.1); all uses are checked in §4. |
| I-1 | sec_intro:103–108 | FIXED | Agrees with [C] §0 (Yoo1 exception, N = 21, 57), [SELF_CONTAINED_SOURCE] §0 (N = 49, 125) and [G] v2 §0 (N = 27, 49, 81, 125). |
| I-2 | sec_intro:83–92 | FIXED | Every claim matches the body (§3.10). |
| I-3 | sec_intro:54–56; main tex:83–90 | FIXED | Optional wording point O1. |
| H-1 | sec_hecke:97–102 | FIXED | Same content as [M1] lines 180–182: ker Fr, and the étale ker V counted r times. Correct for ordinary E over an algebraically closed field of characteristic r. |
| L5-1 | sec_l5:115–133 | FIXED | Step 5 is [SELF_CONTAINED_SOURCE] Step 5 (lines 275–281) almost verbatim: uniqueness via lc = 1; ρ(h_σ) = h_σ for ρ ∈ Gal(Q̄/K_1); the fixed field K_1F_0(N/r); Gal(K_1/Q) = Gal(K_1F_0(N/r)/F_0(N/r)); (H90). |
| L3-1 | sec_l3b:39–43 | FIXED | f_b is Γ(9)-invariant by Lemma 7.5(b), which is the right lemma (lem:char3 = 7.5; report 27's "7.6" was off by one). The conjugation γ'' for f_c is correct (C12). |
| L3-2 | sec_l3b:283–284 | FIXED | At level 9M (M a product of primes ≡ 1 mod 3), Theorem 8.1 does not use (Yoo), by Remark 8.14(2). |
| L2a-1 | sec_l2a:86–94 | FIXED | The arithmetic is restored and verified (C4). It also explains why v_r would have divisor ((r−1)/8)((0)−(∞)). |
| L2b-1 | sec_l2b:381–384 | FIXED | Cites the a = 0 case of Theorem 9.1. That case (first sentence of its proof) is indeed elementary and uses neither (Maz) nor Ogg. |
| L2b-2 | sec_l2b:280–285 | FIXED | Correct and faithful to [O] v4 lines 354–358 and 426–428 (§3.4, C11). |
| L2b-3 | sec_l2b:253–261 | FIXED | Correct (§3.6). |
| L2c-1 | sec_l2c:16–19 | FIXED | Correct by Remark 8.14(2): at 9 \| N with 2 \| N, Case B1 or Prop. 8.12 calls (Yoo) at level 3M₂ with M₂ > 1. |
| L2d-1 | sec_l2d:479–483 | FIXED | Correct; the conclusion "for even N, both cases" also holds for N ≡ 2 mod 4. |

### 2.2 Referee items not carried over in v1

| referee item | = [report 27] | verdict | comparison |
|---|---|---|---|
| [reports 08–09] rev1 correction 3 (novelty) | I-1 | FIXED | The report asks to narrow the sentence and credit N = 21 (Ligozat) and N = 57 (Box). v2 states the [Yoo1] exception "ℓ' ≡ 1 mod 9 and 3 a cube mod ℓ'", which equals the report's 3^{(ℓ−1)/3} ≡ 1. The first exception is ℓ' = 73 (C14). Both levels are named. |
| [reports 05–06] rev1 correction 1 | L3-1 | FIXED | v2 gives the argument requested in report §4: the Γ_0(3)-characters vanish on Γ(9), so f_b is Γ(9)-invariant and f_c is Γ(3^{v+1})-invariant. |
| [reports 01–02] rev1 item 3 / rev2 C4 | L5-1 | FIXED | lc(h_σ) = 1 forces h_σ ∈ K_1F_0(N/r); the cocycle is inflated from Gal(K_1/Q). Step 0 now says that only generation by Γ′ and T is used (sec_l5:76–78). |

### 2.3 Cosmetic items

| report 27 item (v1 line) | v2 location | verdict | note |
|---|---|---|---|
| intro:94, ℓ = 2 sentence vs Mazur | sec_intro:110–113 | FIXED | Sections 10–12 use none of the inputs; Section 9 is the first proof and uses Mazur. Checked: Sections 10–12 use only Lemma 9.3(a), Lemma 9.5 and the a = 0 case, none of which needs (Maz) or Ogg. |
| prelim:157–158, "9 ∤ N" | sec_prelim:158–163 | FIXED | |
| prelim:132–136, variable of [CDT] | sec_prelim:136–138 | FIXED | Z[[q^{1/M}]] ⊆ Z[[q^{1/(2M)}]] is correct. |
| patterns:39–41, cusp forms | sec_patterns:39–42 | FIXED | |
| roots:18–21, (4.1) vacuous for r = 1 | sec_roots:21–22 | FIXED | The reading V₀ = 1 is what the r = 1 proof uses. |
| hecke:102–103, vacuous hypothesis | sec_hecke:106–107 | FIXED | Equivalent statement. |
| hecke:61, double coset | sec_hecke:37, 61 | FIXED | [Shi, §3.3] not checked against the book. |
| hecke:205, Steps (1), (3) | sec_hecke:210–213 | FIXED | |
| hecke:199–201, convergence | sec_hecke:206 | FIXED | |
| l5:122–127, Remark 6.6 (= [reports 03–04] M2) | sec_l5:142–153 | FIXED | Matches [SELF_CONTAINED_SOURCE] Remark 4.3. Both counterexample reasons verified (C5). |
| l5:30–35, 69, 145–149, 176–202 | sec_l5:31–32, 70–78, 165–179, 206–236 | FIXED | |
| l3a:43–44 | sec_l3a:43–55 | FIXED | (C6, C7) |
| l3a:179–181 | sec_l3a:185–194 | FIXED | (C13) |
| l3a:211–214 | sec_l3a:216–237 | FIXED | A(3) = Q^×u_b^Z j^Z F_0(3)^{×3} rederived. |
| l3b:142, f_b used twice (= v2DG S1) | sec_l3b:148 | FIXED | Now f^{[b]}. |
| l3b:62, 73, letter a | sec_l3b:66–101 | FIXED | Renamed α everywhere; the matrix entry a is untouched. |
| l3b:307 (= v2DG S2) | sec_l3b:314 | FIXED | Correct: B0 is reached only with I = ∅ and keeps the original exponent v. Branch B1 descends with I ≠ ∅ and ends in Section 7. |
| l2a:65, 70, 81, 93 | sec_l2a:65–67, 72–73, 84–85, 101 | FIXED | (C12); optional O4 |
| l2b:215–216, 249, 171, citations | sec_l2b:229–230, 270–271, 182–183 | FIXED | |
| l2b:292–293, 363–368, 397–401, reasons | sec_l2b:322–328, 400–414, 442–448 | FIXED | |
| l2b:333, ρ_δ | sec_l2b:364–367 | FIXED | |
| l2b, letters s and d overloaded | — | NOT FIXED (declined) | Acceptable (§2.4). |
| l2b:411–413, N = 65 order | sec_l2b:466–468 | FIXED | |
| l2b:107–108, SL_2(Z/4)^ab | sec_l2b:109–118 | FIXED | Correct (§3.3; C1, C2). |
| l2c:76–77, 264, 268–269, 281–282, 289 | sec_l2c:79–80, 267–275, 287–292, 298 | FIXED | |
| l2d:149–150, 152–153 | sec_l2d:149–159 | FIXED | (C9, C10) |
| l2d:209, 310, 346–347, 366–367 | sec_l2d:215–216, 317–318, 353–355, 375 | FIXED | Optional O2 at 353–355. |
| bib: [OT] "(4)", [Lig] pages | sec_bib:34–35, 58 | FIXED | |
| build: 122 PDF-string warnings | titles | FIXED | 0 remain. |
| [report 14] S3 (optional) | sec_hecke:176–177 | FIXED | Integrality of Y: flat over X with generic fibre a field. This holds because Q ≠ 0 makes c₀κ a non-square. |

### 2.4 The declined item

Declining the global renaming of s and d in Section 10 is acceptable.
- Every use is defined where it occurs.
- None of the overloading causes a mathematical ambiguity.
- The text follows the accepted source [O] letter for letter.

Two sentences use d in two senses at once:
- sec_l2b:168, "Conjugation by α_d does not change the entry d of γ";
- the (GC) paragraph at sec_l2b:133–143.

A local rewording of these two places is low-risk (optional O3).

## 3. New mathematical text

I derived each claim myself; computational claims were checked exactly (§7).

**3.1 Corollary 4.5 and Remark 4.6 (sec_roots:138–160). Correct.**
- If g = cG^ℓ and g∘γ/g is constant, then (G∘γ/G)^ℓ is constant. A meromorphic function with constant ℓ-th power is constant, so ψ is a character.
- ψ has finite order, because g ∈ 𝓛. It is trivial on Γ(m) for G ∈ 𝓛_m.
- The first statement (pat(g) = 0 ⇔ g = cG^ℓ) does not need the hypothesis, and neither do Lemmas 4.2 and 4.4.
- Remark 4.6, sufficiency: for v = ∏η(δz)^{c_δ} with Σc_δ = 0, the exponents 24c_δ satisfy (Lig). So v^{24} ∈ F_0(N), v∘γ/v ∈ μ₂₄ is constant, and fv is an eigenfunction.
- Remark 4.6, counterexample: Γ = SL_2(Z), f = 1, v = (η(z)/η(2z))^{24ℓ} = q^{−ℓ}W with W ∈ 1+qZ[[q]].
  - v ∈ 𝒱, and v is invariant under Γ_0(2), so v ∈ 𝓛.
  - The product exponents are 24ℓ[n odd], so pat(v) = 0.
  - G = Δ(z)/Δ(2z) ∈ F_0(2) ⊂ 𝓛_Q, and G^ℓ = v.
  - G∘S = 2^{12}Δ(z)/Δ(z/2), so G∘S/G = 2^{12}q^{3/2}(1 + 24q^{1/2} + …) is not constant.
  - Any other admissible G is a rational multiple of this one. So the second statement really fails without the hypothesis.
  - Verified in C3, with a control showing that G∘T/G = 1 is reported as constant.

**3.2 Uses of Corollary 4.5.** See §4. Every use satisfies the hypothesis.

**3.3 Abelianisation of SL_2(Z/4) (sec_l2b:109–118). Correct.**
- SL_2(Z)^ab = Z/12 is generated by T (S ↦ −3).
- SL_2(Z/4)^ab is a quotient of it, and T⁴ = 1, so its order divides 4.
- K = {1+2X : tr X = 0} ≅ F_2³. The map κ₀ = x₁₁+x₁₂+x₂₁ is linear and conjugation-invariant: its zero set is {0} ∪ {invertible trace-0 X}.
- G/ker κ₀ is a central extension of S₃ by Z/2 of order 12. H²(S₃, Z/2) = Z/2, so it is S₃ × Z/2 or Dic₃, and the cyclic-abelianisation argument picks Dic₃.
- The unique cyclic quotient of SL_2(Z) of order 4 is ker ψ₂, so ψ₂ is trivial on Γ(4).
- C1 checks all of this, including that the quotient is not S₃ × Z/2. C2 checks independently that ψ₂ = i^φ vanishes on 2729 elements of Γ(4); controls show it is not trivial on Γ(2), and that the 3-part of φ is not trivial on Γ(4).
- Also checked: SL_2(Z/8)^ab is cyclic of order 4.

**3.4 Sentence after Lemma 10.11 (sec_l2b:280–285). Correct.**
- k₂ = kk₁ with k₁ ∈ L₀, so q′(k₂) = κ(q′)k₂ for the left action.
- κ_B ∈ {1, χ_r} (Step 4(iii)) and κ_H ∈ {1, ψ₂} (Step 3).
- κ_B(−1)κ_H(−1) = 1, because κ is a character of Q′ = Q̃′/{±1}.
- This leaves exactly 1, χ_r (r ≡ 1 mod 4) and χ_rψ₂ (r ≡ 3 mod 4) (C11).
- For the right action, k₂∘γ′ = κ(q′)^{−1}k₂. This matches [O] v4 ("k_2∘γ = κ(γ)^{−1}k_2").
- It is indeed not used later; Remark 10.20(1) uses only θ′_B = 1.

**3.5 Remark 12.4(2), (3) (sec_l2d:149–159). Correct.**
- (2): (Z/2^a)^× has exponent 2 for a ≤ 3, so φ² = 1 and χ = φ(d)θ_v is Galois-compatible. For a ≥ 4 there is φ of order 4 with φ(−1) = 1, so γ ↦ φ(d) is a 2-primary character trivial on −1 that is not Galois-compatible (C10).
- (3): for a = 1, χ(D_t) = χ(T)^{y/t}χ(Λ₁)^{y²/(2t)}, with t = 1+y. This is (12.1) with y = 2y₀. Every element of the image of Γ(16) has x ≡ y ≡ 0 and t ≡ 1 mod 16, which gives triviality.
- C9 checks the image G of Γ_0(2) in SL_2(Z/2^f) for f = 4, 5, 6:
  - |G| = 2^{3f−2}, and G is generated by T and R₂;
  - G^ab = Z/8 × Z/4, generated by T and R₂;
  - the image of Γ(16) lies in [G,G];
  - control: Λ₁⁴ ∈ Γ(8) does not lie in [G,G].

**3.6 Step 4(ii) of Lemma 10.11 (sec_l2b:253–261). Correct.**
- 𝒲 is a 1-dimensional L₀-space containing g₁⁰.
- G_Q-stability follows from (2.1) and (GC): θ₁(α_d q α_d^{−1})^d = θ₁(q).
- c_σ = σ(s)/s ∈ L₀ has coefficients in K₁, hence lies in K₁F₀(M), and it is a cocycle.
- (H90) for K₁F₀(M)/F₀(M) (Galois group Gal(K₁/Q)) gives s₁ = us ∈ 𝓛_Q.

**3.7 sec_l2a:84–94. Correct.**
- γ(z)/8 = γ″(z/8) with γ″ = (a, b/8; 8c, d) ∈ Γ(64r) for γ ∈ Γ(512r) (C12, with control).
- (s/d) = χ_r(d) is 1 for d ≡ 1 mod r.
- For r ≡ 1 mod 8, gcd(r−1, 12) ∈ {4, 12}. Either (r−1)/8 < n_r, or (r−1)/8 = (3/2)n_r. Never a multiple (C4: all 4466 such primes below 2·10⁵, with a control).
- Case r ≡ 5 mod 8: the order of u_r/(j−1728) at an elliptic point is −1, which is correct.

**3.8 sec_l3b:39–43. Correct.**
- Lemma 7.5(b): all of Hom(Γ_0(3), μ₃) factors through Γ_0(3) mod 9, so f_b is Γ(9)-invariant.
- 3^{v−1}γ(z) = γ″(3^{v−1}z) with γ″ = (a, 3^{v−1}b; c/3^{v−1}, d) ∈ Γ(9) for γ ∈ Γ(3^{v+1}) (C12, v = 2, 3, 4, with a control at Γ(3^v)).

**3.9 sec_l5:70–78 and 115–153. Correct.**
- Step 0:
  - case r | N/r: γT^{−k} has upper-right entry b − ka ≡ 0, and Λ′ = Γ′⟨T⟩ as a set;
  - case r ∤ N/r: Γ(N/r) maps onto SL_2(F_r) by CRT;
  - the lower triangular group is the stabiliser of a point of P¹ under a 2-transitive action, hence maximal (C8, r = 3, 5, 7);
  - the index count r versus r+1 is correct.
- Step 5: see L5-1.
- Remark 6.6: the list of uses of ℓ ≥ 5 is complete (Lemma 6.3 covers Step 6). Both ℓ = 3 counterexamples are verified (C5):
  - (η(z)/η(9z))³ satisfies (Lig) at level 9, has pattern 0 mod 3 and divisor (0)−(∞), so it is a Hauptmodul and not a constant times a cube;
  - (η(3z)/η(9z))⁴ satisfies (Lig) at level 27 and has pattern [3 ∥ n]; g₁ would need the pattern 1 − [3 | n];
  - at level 9, integral orders at all cusps force every eta-exponent ≡ 0 mod 3. This is exhaustive over residues mod 24, hence a proof; with genus 0 and Remark 6.8 it gives "every f ∈ A₃(9) has pattern 0". Control: the analogous statement fails at level 27.
- Lemma 6.7(b), injectivity and division in Z_ℓ: correct.

**3.10 Introduction and abstract. Correct, nothing beyond the body.**
- sec_intro:54–56: the two parts not deduced from statements on functions are listed correctly: Yoo for 9 ∤ N with a prime ≡ 2 mod 3, and Ohta for ℓ = p.
- The use of (Yoo) inside the proof of C(ii) for 9 | N is stated at :79–81 and in Remark 15.3(1) (optional O1).
- sec_intro:76–79: the passage to A, B′ and B (ℓ ≠ p) is formal; for ℓ = p, Ohta.
- sec_intro:83–92:
  - ℓ = 2: Theorems 10.1 and 11.1 give Q^×U(j−1728)^Z F^{×2}. For 4 | N this equals Theorem 12.1's group, because j−1728 ∈ U(4)F_0(4)^{×2} (sec_l2d:191–192).
  - ℓ = 3: elliptic points of order 3 exist exactly for N ∈ N_c, which are the "levels of case (ii) not divisible by 9". Theorem 7.1 covers A^j, and Corollary 8.3 gives A = A^j for 3 ∤ N. Nothing is claimed for 3 ∥ N.
- sec_intro:103–113: the novelty claims agree with [SELF_CONTAINED_SOURCE], [C] and [G] v2 (see I-1); for 9 | N with report 05 rev1 §4 ("claim of novelty stands"); and the ℓ = 2 dependency claims are correct.
- Abstract (main tex:83–90): "All results proved here are obtained by one method" plus the two named exceptions (Yoo at some levels, Ohta at ℓ = p). This is accurate. CDT and Eichler–Shimura are named.

**3.11 Other new reasoning, all correct.**
- Lemma 7.3 (C6, C7): u = d² has order 3 for r ≠ 3; τ_iγτ_{iu}^{−1} ∈ Γ_0(N) for elliptic elements of order 3. Control: u = 1 occurs for r = 3.
- Lemma 7.9(a) (C13): 400 constructions satisfy (Lig) with the right pattern. Control: ε(M₀) ≠ 0 violates (Lig).
- Prop. 7.10 Steps 1–2.
- Lemma 10.8 (s ≡ 1, 5 mod 8).
- Lemma 10.14 (C7: τ_iγ₀τ_{−i}^{−1} ∈ Γ_0(N) for elliptic γ₀ of order 4; control with j′ = j).
- Lemma 10.18 (Möbius lift with sum 0).
- Prop. 10.19 Step 2 (UB = r ≡ 1 on F₂; support computations).
- Corollary 11.2 proof (P¹(F₂), faithful action, π_*div).
- Remark 11.13(2): the reformulation is equivalent, by the same argument as Corollary 10.2.
- (DU)(iii).
- Lemma 5.4 convergence.
- Step 6 of Lemma 12.11 (optional O2).

## 4. Uses of Corollary 4.5

I grepped `cor:patzero` over all files; there are no other uses.

| use | statement used | g | hypothesis |
|---|---|---|---|
| sec_l2a:139, Lemma 9.6 | first only | w·u₀^{−e₁} ∈ A(r^a) | invariant |
| sec_l3a:109, Lemma 7.6 | first only | f ∈ A(N) | invariant |
| sec_l2b:335, Lemma 10.15 | second | fv, v ∈ 𝓔₃(N) | eta quotient with Σ = 0, holds |
| sec_l2b:422, proof of Thm 10.1 | second | f/v, v ∈ 𝓔₃(N) | holds |
| sec_l2c:250, proof of Thm 11.1 | second | f/v, v ∈ 𝓔₃(2M) | holds |
| sec_l2d:312, Lemma 12.11 Step 3 | second | g^{(r)} = const·F′v′, v′ ∈ 𝓔₃(L) (Lemma 10.3(b)) | holds |
| sec_l2d:449, proof of Thm 12.1 | second | F/v, v ∈ 𝓔₃(N) | holds |
| sec_l2d:471, Rem. 12.15(2), not used | first suffices | g/v′ | holds |
| sec_l2c:35, sec_l2d:42 | carry-over lists | — | — |

sec_j1, sec_j1pp and sec_final do not use Corollary 4.5. Products of the E_k enter only through Lemma 4.2 (sec_j1:247, 282; sec_j1pp:198), which needs no eigenfunction hypothesis.

## 5. Unintended changes and numbering

**Hunks.** I went through all 69 hunks in scope:
- main 2, intro 4, prelim 2, patterns 1, roots 3, hecke 6, l5 6;
- l3a 4, l3b 9, l2a 3, l2b 13, l2c 6, l2d 8, bib 2.

Each is one of:
- a report 27 item (§2);
- a `\texorpdfstring` title change;
- [report 28] I-1 / I-2 / O-0 / O-1 text (sec_intro:54–56, 76–79, 125–133; main tex:83).

No hunk changes mathematics without such a justification. The [report 28]-justified N = 21 sentences (sec_intro:128–132) are outside report 27's scope. I spot-checked them against the stored text copies: Yang Table 1 row 21 is 2·7·13 (cyclic); DEHMZ Table 2 gives [364], and §6.2 says the rational cusps generate an index-2 subgroup. They are consistent.

**Process wording.** The added lines contain no process or tool wording. A word check gives 0 hits in every v2 .tex file and in the PDF text.

**Numbering.**
- The `\newlabel` lists of the rebuilt v1 and v2 differ by exactly one line, `rem:eigen 4.6`.
- The ordered sequences of numbered environments differ only by that remark, which is the last item of Section 4.
- The 20 numbered equations are unchanged.
- 116 theorem-like statements in both versions; exactly five bodies differ (`stmt_diff.py`):
  - Lemma 4.2 and Corollary 4.5;
  - Lemma 5.2, Lemma 8.5 and Lemma 9.4.

  Only Corollary 4.5 changes in content. Lemma 5.2's parenthetical is equivalent to v1's.

## 6. Build

pdflatex run three times on a copy in the separate build directory:
- 74 pages; 0 errors; 0 undefined references or citations; 0 multiply defined labels; 0 overfull boxes;
- 0 "Token not allowed" warnings (v1 had 122);
- 4 underfull hboxes (badness ≤ 1478; at sec_hecke Lemma 5.4, sec_l2b Lemma 10.3(b) and sec_l2d Lemma 12.10) and 3 underfull vboxes. Cosmetic.

The rebuilt PDF has the same size as the packaged one (806767 bytes), and its pdftotext output is identical. The PDF's own hash differs (8233df29…94a9), as expected for a fresh build.

## 7. Checkers

Standard library only, no `assert`, exit code 1 on any failure. Output is identical under `python3 -I` and `python3 -I -O`.

```
python3 -I    check_deltaA.py > out_I.txt     # exit 0
python3 -I -O check_deltaA.py > out_IO.txt    # exit 0; cmp: identical
python3 -I stmt_diff.py the v1 package the v2 package > stmt_diff_out.txt   # same under -I -O
```

- check_deltaA.py result: "checks: 101, failures: 0 / RESULT: ALL CHECKS PASSED", of which 23 are negative controls, all rejected as they should be.
- The script fails closed: during development an undersized sample made it exit 1 with "RESULT: FAIL".

| file | sha256 |
|---|---|
| check_deltaA.py | 90b0a36c45e6ac7cba72a70aaf9184121286c248497d84e79c7433aad77dae4e |
| out_I.txt = out_IO.txt | f6b61bceab2303771d64ef832937d0b026cf72b28e8aeead1aa0aea36ec4124f |
| stmt_diff.py | 7447ef3beb28d2b817c551c1544dec249243ee09c6f3346a834ff11ba95ea881 |
| stmt_diff_out.txt | 17bf1572210fc2244a96840019b8db7ed701d73b32b79f1f176332654e1adf25 |
| labels_v1.txt / labels_v2.txt | 5bc65a3c… / a2f7344f… |

What each check covers:
- C1: SL_2(Z/4)^ab, K, κ₀, Dic₃; controls x₁₁, S₃×Z/2, SL_2(Z/2).
- C2: ψ₂ on Γ(4) via the Z/12 character.
- C3: Remark 4.6.
- C4: L2a-1 arithmetic.
- C5: Remark 6.6.
- C6, C7: Lemmas 7.3 and 10.14.
- C8: Step 0 and maximality.
- C9, C10: Remark 12.4.
- C11: list of κ.
- C12: γ″ conjugations.
- C13: Lemma 7.9(a).
- C14: the [Yoo1] exception set.

## 8. Fixes

**Required:** none.

**Optional:**
- **O1** (sec_intro:54–56): add "(Yoo's theorem is also used in the proof of Theorem C(ii) at levels 9 | N with a prime divisor ≡ 2 mod 3)". Otherwise the sentence can be read as an exhaustive list of uses of earlier theorems. The dependence is already stated at :79–81 and in Remark 15.3(1).
- **O2** (sec_l2d:353–355): "the finite Galois extension of F_0(L′) generated by the coefficients of g₁⁰" should be "K₁F_0(L′), with K₁ a finite Galois extension of Q containing the coefficients of g₁⁰". The coefficient field need not be Galois over Q; the cross-reference to Step 4(ii) already gives the right construction.
- **O3** (sec_l2b:168 and 133–143): reword locally where d means both ε(σ) and the matrix entry.
- **O4** (sec_l2a:72–73): "the proof of that lemma does not use anything from the present section" is true of the part used, ψ₂ trivial on Γ(4). The statement ψ₂² = sgn of Lemma 10.5 does rely on the definition and Lemma 9.3(a). Say "the part used here".
- **O5**: optionally reference Remark 4.6 from Corollary 4.5.
- **O6**: the 7 underfull boxes.

## 9. Overall verdict

**ACCEPT** for the J_0 part and the general framework of v2: main tex b0e7f8ea…, package SHA256SUMS d6e5843b….
