
# Report 27: faithfulness review of the J_0 part and the general framework

Paper: "Rational torsion of modular Jacobians" (the source package, 70 pages).

Scope:
- abstract and introduction (Theorems A and C(i)–(iii));
- sec_prelim, sec_patterns, sec_roots, sec_hecke;
- sec_l5, sec_l3a, sec_l3b, sec_l2a, sec_l2b, sec_l2c, sec_l2d;
- the J_0 part of sec_final;
- sec_bib.

Line numbers are from `cat -n` of the package files.

## 0. Overall verdict

**NEEDS FIX (minor revision).** Theorem A is assembled exactly as the sources prove it:
- ℓ ≥ 5 by [SELF_CONTAINED_SOURCE];
- ℓ = 3 by [C], [D], and (Yoo) at the stated levels;
- ℓ = 2 through the four cases [G]/[O], [E], [F].

No main theorem has to change.

What has to be fixed:
- **One must-fix.** Corollary 4.5 (cor:patzero) states more than its source and is false as worded (M-1). Every use in the J_0 sections satisfies the missing hypothesis, so no result is affected there.
- **Nine minor items:**
  - three overstatements in the introduction (I-1 to I-3);
  - dropped justifications in Lemma 6.5 Step 5 (L5-1), Lemma 9.3(d) (L2a-1) and Lemma 8.4 (L3-1, L3-2);
  - one incorrect sentence in the μ_p-model Eichler–Shimura derivation (H-1);
  - incomplete ℓ = 3 dependence sentences at even level (L2c-1, L2d-1);
  - three small gaps in sec_l2b (L2b-1 to L2b-3).
- **Three referee corrections not carried into the paper:**
  - [reports 08–09] rev1 correction 3 (novelty);
  - [reports 05–06] rev1 correction 1 (f_b, f_c ∈ 𝓛);
  - [reports 01–02] rev1 item 3 / rev2 C4 (Lemma D Step 5), from the precursor reports of [SELF_CONTAINED_SOURCE].
- Everything else is cosmetic.

The build and the paper rules pass.

## 1. Hashes

`sha256sum -c SHA256SUMS`: all 20 files OK. SHA256SUMS itself is f003c589b449d58d8fc90fa7b2498b861fcb06a5aa86722303325db82cad0da1.

**Package files**
- main tex: 8d3adfef735262cb67682bd6dc6655a04f2759ee62dbfffcba173769822d4f59
- PDF: 4444f1483c51ddd09e1ef9d9768d6217b032726d834dd5fa120c2fd880cf73f1
- sec_intro: b6538423…
- sec_prelim: 23ee281b…
- sec_patterns: 18418e5b…
- sec_roots: 2d34fb08…
- sec_hecke: 658b07b9…
- sec_l5: b8c21e32…
- sec_l3a: 21566073…
- sec_l3b: 88bc2306…
- sec_l2a: ba45be8e…
- sec_l2b: 697a4924…
- sec_l2c: 05025009…
- sec_l2d: 7818cb95…
- sec_final: 80dc8bce…
- sec_bib: 713f6911…
- NOTE: e5cec7a0…
- WORKLIST: 28370f80…

**Sources** (all verified)
- [SELF_CONTAINED_SOURCE] e3d8c6cff2134093f651c947c0ecd5fa5479fababd8ddc3b0a47499bd24893d4
- [C] db84e0e86eecf5db1ff4f9ab77deece42344dbf294ada17552423cb2aeaf9a1f
- [D] 2a2458cb0e26b81e6c2825714f37d0e319ea231d4db5c084ada72ae08ccc88ed
- [G] v2 9ee31461c2a9a94674110078664d18c9ffa437ed997009fd05bdbfe7b8944d57
- [O] v4 05359c7ea5b1dc0a3c6b161cd909342411f2c24fed01fd53ad24c46897464341
- [E] cb4e6a9eb0837da0586189665ccb2cce88e0d9746f463331b32f1a2effe307e6
- [F] f640022c97bcf9e262669ed1e466454cd55e17397de77f24f26b63ce4fdf5ad3
- Also used by the paper: [THREE_PRIMARY_SOURCE] = verification/core/proofs/THREE_PRIMARY_PROOF.md, 1432a68f76b519070b7d5f92db62ea8255fe30f46f50332dacb432cd41bef2d2 (see section 6).
- For the [G] diff: an intermediate revision of TWO_PRIMARY_PROOF.md, bb28a763e77ffdc0….

**Referee reports read** (sha256 prefix)
- [reports 03–04]: rev1 72506106, rev2 f21e8225
- [report 07] delta: cfbeb7ef
- [reports 01–02] (precursor of [SELF_CONTAINED_SOURCE]): rev1, rev2
- [reports 08–09]: rev1 672f5542, rev2 04a2145a
- [reports 10–11]: rev1 0808bed9, rev2 050c89fd
- [report 14] delta: 39ae3838
- [reports 12–13]: rev1 be3296a1, rev2 d13f845e
- [reports 15–16]: rev1 6cf22c5a, rev2 b9767fa3
- [reports 17–18]: delta 1aff8c10, delta_v3 ef7b131b
- [reports 19–20]: rev1 df69738f, rev2 9bcbc522
- [reports 21–22]: rev1 b8561416, rev2 95abf8df
- [reports 05–06]: rev1 1573ad4d, rev2 d533c9a2
- [reports 23–24]: rev1, rev2 (for the sec_hecke items)

## 2. Build and paper rules

**Build** (pdflatex three times, in the separate build directory)
- 70 pages; 0 errors; 0 undefined references or citations; 0 multiply defined labels; 0 overfull boxes.
- 5 underfull hboxes (badness ≤ 1478) and 1 underfull vbox.
- 122 hyperref "Token not allowed in a PDF string" warnings, from math in section titles. Cosmetic; `\texorpdfstring` removes them.
- The rebuilt PDF has the same size (779351 bytes), and its pdftotext output is identical to the packaged PDF's. Only the sha256 differs, because of the time stamp: 17fcf91a99ebeaafb647af51d635f5e1521995c927adb525d7484951aebacb8d.
- The bibliography has 43 entries; each is cited and every cited key is defined.

**Paper rules**
- **Authors:** "[Authors to be decided]" (main tex:70). The PDF Author metadata field is empty.
- **No process history:** no draft, version, correction, referee or review wording anywhere.
- **No tools, agents, reviews or local paths:** none in any .tex file or in the PDF text. A word check gives 0 hits in both.
- **Wording that is acceptable:**
  - "computer-assisted" at sec_l2b:415 describes the cited BGG work;
  - "floating-point computation" at sec_l2b:419 and sec_l3b:318 is stated as not part of any proof;
  - "exact computation in integer arithmetic" at sec_final:65 is likewise stated as not used by the proofs.

## 3. Section-by-section verdicts

Severity:
- **must-fix:** a false or overstated mathematical statement;
- **minor:** fix before release (dropped step, imprecise claim, or a referee item not carried over);
- **cosmetic:** optional.

### Abstract and Introduction: NEEDS FIX (minor)

Checked and correct:
- **Theorem A:** correct assembly (section 4).
- **Theorem C(i):** [SELF_CONTAINED_SOURCE].
- **Theorem C(ii):** exactly "9 | N or N ∈ N_c" (sec_l3a:9–11), that is [C] and [D].
- **Theorem C(iii):** [O], [E], [F], and Cor. 12.2.

Issues:
- **I-1 (minor; referee item not carried over).** sec_intro:90–92, the novelty sentence for ℓ = 3 at "N = 3M with all primes of M ≡ 1 mod 3", says too much.
  - [C] §0 (lines 34–40, after [reports 08–09] rev1 correction 3) says N = 3ℓ′ was already known by [Yoo1], except when ℓ′ ≡ 1 mod 9 and 3 is a cube mod ℓ′. N = 21 (Ligozat) and N = 57 (Box) were also known.
  - The sentence also lacks the qualifier "apart from individual levels at which the whole group had been computed":
    - [SELF_CONTAINED_SOURCE] §0 has it for ℓ ≥ 5 with ℓ² | N (levels 49 and 125);
    - [G] v2 §0, lines 45–47, has it for ℓ = 2 (levels 27, 49, 81 and 125).
  - Fix: qualify the sentence accordingly.
- **I-2 (minor).** sec_intro:77–81 ("the function j has to be added") reads as a statement about A_3(N).
  - At N = 3M ∈ N_c only the statement for A^j(N) is proved (Theorem 7.1).
  - A(M) = A^j(M) is proved only for 3 ∤ M (Corollary 8.3).
  - For ℓ = 2 the sentence is correct.
- **I-3 (minor wording).** Two sentences claim too much:
  - sec_intro:54, "All three theorems are consequences of statements on functions";
  - main tex:82–83, "All results are obtained by one method".
  - Neither holds for Theorem A at ℓ = 3 at the (Yoo) levels, nor for Theorem B at ℓ = p. This is clarified only later (sec_intro:34 and 75–77). Fix: qualify both sentences.
- **Cosmetic.** sec_intro:94: "for ℓ = 2 it uses none of them" is immediately followed by the mention of Mazur in Section 9.
- **Checked and fine:**
  - sec_intro:9–12 (Maz, BM, Yoo2 Conj. 1.2/1.3);
  - sec_intro:84–90 (prior work, G2-2; "no infinite family" is consistent with [G] v2 §0 and the novelty sections of [reports 19–20] and [reports 21–22] rev1 reports);
  - sec_intro:92–96 (the ℓ = 2 proof is free of Yoo, Mazur and Ohta; see section 4);
  - items C1, C6, C7, P2-1 and 4N2-6.

### sec_prelim: FAITHFUL

- Matches [SELF_CONTAINED_SOURCE] §1.1–1.2.
- lem:kummer generalises [SELF_CONTAINED_SOURCE] Cor. B and C; lem:R8 is new and its proof is correct.
- (CDT) has the Δ sentence; (Maz) has Ogg for the order.
- (Yoo) is consistent with the arXiv abstract of [Yoo2]: ℓ² ∤ N, plus "3 ∤ N or N has a prime divisor ≡ −1 mod 3" when ℓ = 3.

Cosmetic:
- sec_prelim:157–158: add "and 9 ∤ N".
- sec_prelim:132–136: [CDT]'s q_C convention is not mentioned. Harmless, since Z[[q^{1/M}]] ⊂ Z[[q_C^{1/M}]].

### sec_patterns: FAITHFUL

- Matches [SELF_CONTAINED_SOURCE] Lemmas 2.1–2.3 and Corollary 2.4.
- ops(c) is [O] Lemma 3.1(c).
- Lemma 3.2(b)–(d) is correct, including the restored 2.2(d) ([reports 03–04] rev2 C1).

Cosmetic: sec_patterns:39–41. [Shi, Theorem 3.52] concerns cusp forms; say "for large s, fΔ^s is a cusp form".

### sec_roots: NEEDS FIX (one must-fix)

**M-1 (must-fix).** sec_roots:139–141, Corollary 4.5, second sentence: "G∘γ = ψ(γ)G for γ ∈ Γ".
- The class 𝒱 of Definition 4.1 (sec_roots:4–13) does not require v to be an eigenfunction of Γ.
- Counterexample: take Γ = SL_2(Z), f = 1 and v = (η(z)/η(2z))^{24ℓ}. Then pat(g) = 0 and G = (η(z)/η(2z))^{24}, but G∘S/G is not constant.
- The proof (sec_roots:146–148) silently assumes the missing hypothesis.
- The source, [O] Corollary 3.2 (lines 260–268), has v ∈ E_3(N), which consists of eigenfunctions of Γ_0(N).
- Every use in the J_0 sections has g an eigenfunction: sec_l2a:130, sec_l3a:103, sec_l2b:304 and 377, and the uses in sec_l2c and sec_l2d.
- Fix: add "if g∘γ/g is constant for all γ ∈ Γ", or restrict 𝒱.
- The J_1 reviewer should confirm the uses with products of E_k.

Faithful otherwise:
- Lemmas 4.2 and 4.4 and Remarks 4.3(1)–(5) match the sources.
- The ν_l correction, the factor M and the trace argument are present.
- The (2j−1)^5 example was rechecked (s = 16, d = 10).
- Remark 4.3(3)–(5) covers 4N1-m11 and 2M2-m1.

Cosmetic: sec_roots:18–21. eq:hyp31 is vacuous for r = 1 (inherited from the source).

### sec_hecke: NEEDS FIX (minor)

Faithful:
- Lemma 5.2 matches [SELF_CONTAINED_SOURCE] Lemma H (r = ℓ allowed). The even-level clause follows [SELF_CONTAINED_SOURCE] and [E] §1(6).
- The (ES), (FG) and (DU) set-up at r = 2, Lemmas L1 and L2, and the ℓ = r = 2 proof match [G] §4:
  - Raynaud §2.1, Oort–Tate G_{a,b};
  - duality and pull-back, α* = −λ⁻¹ (Milne 6.9);
  - t → t/α;
  - the semilocal ring.
- Items R2-a, R2-b, C6 and G2-6 to G2-9 are applied.

**H-1 (minor; the R2-c text, relevant to J_1 too).** sec_hecke:96–98, "For each of the other r subgroups the quotient is (E^{(1/r)}, V∘φ)".
- In characteristic r an ordinary E has only two subgroups of order r: ker Fr and the étale subgroup ker V.
- [M1] lines 180–181 phrase it correctly: ker V is counted r times. Fix: reword as in [M1].

Cosmetic:
- sec_hecke:102–103: "if ℓ = r = 2 assume that the level is odd" is vacuous, since r ∤ level already gives it.
- sec_hecke:61: the double-coset fact is stated without a reference; cite [Shi §3.3].
- sec_hecke:205: "Steps (1) and (3) above are unchanged" is loose; only the divisor computation of Step (3) is reused.
- sec_hecke:199–201: the convergence clause is missing.

### sec_l5: NEEDS FIX (minor)

Faithful:
- Theorem 6.1 = [SELF_CONTAINED_SOURCE] Theorem A + Corollaries B and C.
- Lemma 6.5 Steps 0–4 and 6 = [SELF_CONTAINED_SOURCE] §4.
- Lemma E is valid for every ℓ.
- Remark 6.8 = [D] Remark 5.1.
- Proposition 6.10 = [SELF_CONTAINED_SOURCE] Proposition 7.1.

**L5-1 (minor; a step reduced to an assertion).** sec_l5:108–112, Lemma 6.5 Step 5.
- The paper states that h_σ lies in K_1F_0(N/r) and depends only on σ|K_1, without proof.
- [SELF_CONTAINED_SOURCE] Step 5 (line 275 onward) gives three arguments:
  - uniqueness, via lc = 1;
  - ρ(h_σ) = h_σ for ρ ∈ Gal(Q̄/K_1);
  - the fixed field of Gal(Q̄/K_1) in L_0 is K_1F_0(N/r).
- The paper also omits the identification Gal(K_1F_0(N/r)/F_0(N/r)) = Gal(K_1/Q) that the finite (H90) needs.
- These sentences were requested by the precursor referees ([reports 01–02] rev1 item 3, rev2 C4). Fix: restore them.

Cosmetic:
- sec_l5:122–127, Remark 6.6:
  - the list of uses of ℓ ≥ 5 is incomplete ([reports 03–04] M2: also the elliptic points and ℓ ∤ 24);
  - it does not name Lemmas I and D;
  - it drops the two short reasons for the ℓ = 3 counterexamples.
- Small dropped justifications at sec_l5:30–35, 69, 145–146, 149, 176–177, 187 and 200–202.

### sec_l3a: FAITHFUL

- N_c (sec_l3a:9–11) is exactly [C]'s Nc.
- Theorem 7.1 = [C] Theorem C + Corollaries C1 and C2.
- All lemmas, and Proposition ind3C, match [C].
- Lemma N for general ℓ is backed by [C] Lemma N, Remark (1).
- Referee items p3c rev1 item 1 and rev2 item 5 are applied.

Cosmetic: shortened reasons at sec_l3a:43–44, 179–181 and 211–214.

### sec_l3b: NEEDS FIX (minor)

Faithful:
- Theorem 8.1 = [D] Theorem D.
- Theorem 8.2 = [D] Corollary E, with the D2-2 case split; saturation is claimed only for 9 | N or N ∈ N_c.
- Corollary 8.3 = [D] Corollary F, with D2-3.
- Lemmas 8.5–8.13 match [D] and [THREE_PRIMARY_SOURCE].
- Remark 8.14 covers D2-5 and D2-6; the M = 91 example is labelled as not part of the proof.

Issues:
- **L3-1 (minor; referee item not carried over).** sec_l3b:45–58, Lemma 8.4: the proof never says why f_b and f_c lie in 𝓛 ([reports 05–06] rev1 correction 1, report lines 74–79 and 134).
  - Fix: "f_b is Γ(9)-invariant (Lemma 7.6(b)), so f_c is Γ(3^{v+1})-invariant."
- **L3-2 (minor).** sec_l3b:277, proof of Corollary 8.3: "f(9z) = c u h³" has no citation.
  - Fix: cite Theorem 8.1 at level 9M. At that level Theorem 8.1 does not use (Yoo) (Remark 8.14(2)).

Cosmetic:
- sec_l3b:142: f_b is used for two different things.
- sec_l3b:62 and 73: the letter a is used twice.
- sec_l3b:307: "2 ≤ w ≤ v" can be "w = v".

### sec_l2a: NEEDS FIX (minor)

Faithful:
- Theorem 9.1 = [G] Theorem G with Corollaries G1 and G2. For r = 3 it now goes through Theorem 8.1 instead of [THREE_PRIMARY_SOURCE] Theorem 3; this is a valid change of route.
- (Maz) is used only at sec_l2a:137; Ogg is cited at sec_l2a:85.
- Items G2-1 to G2-5 and [reports 12–13] rev1/rev2 are applied.

**L2a-1 (minor).** sec_l2a:84–85.
- The paper drops [G]'s arithmetic: (r−1)/8 < n_r unless gcd(r−1, 12) = 12, and in that case (r−1)/8 = (3/2)n_r, so it is not a multiple of n_r.
- It also says "the divisor" where the coefficient (r−1)/8 is meant.
- Fix: restore [G] v2 lines 173–176.

Cosmetic:
- sec_l2a:81: the reason for invariance under Γ(512r) is missing.
- sec_l2a:65: the reason for "no map to μ₂" is missing.
- sec_l2a:93: add c′ ∈ Q^×.
- sec_l2a:70: forward reference to Lemma 10.5 (not circular).

### sec_l2b: NEEDS FIX (minor)

Faithful:
- All statements match [O] v4.
- (GC) is stated with d = ε(σ) ∈ Ẑ^× (sec_l2b:124–131); Step 4(iii) is at sec_l2b:245.
- Corollary 10.2 is a correct Mordell–Weil statement.
- The Yoo/Mazur–Ohta dependence concerns only the assembled statement (sec_l2b:23–25).
- The N = 65 remark (sec_l2b:408–427) cites BGG Theorem 4.2 and §5.2.4 and Box §4.5, and is labelled as resting on a floating-point computation outside any proof.
- The BGG initials are correct.

Issues:
- **L2b-1 (minor).** sec_l2b:348–349: the base case A(1) is not cited.
  - Cite the a = 0 case at sec_l2a:134 and sec_l2a:8–9, and say it uses neither Mazur nor Ogg. This matters for the Mazur-free claim at sec_l2b:21–23.
- **L2b-2 (minor).** sec_l2b:258–259 (not used later):
  - it drops the source's justification κ_B(−1)κ_H(−1) = 1;
  - under the paper's convention the list should be for κ⁻¹.
- **L2b-3 (minor).** sec_l2b:239–240: (H90) is applied to a G_Q-action, but it is stated only for finite extensions (sec_prelim:141). Restore the source's reduction to K_1F_0(M)/F_0(M).

Cosmetic:
- Missing citations at sec_l2b:215–216, 249 and 171.
- Elided reasons at sec_l2b:292–293, 363–368 and 397–401.
- ρ_δ is not introduced (sec_l2b:333).
- The letters s and d are overloaded.
- sec_l2b:411–413: the claim that the elliptic points map to two rational points comes before the floating-point disclaimer. Move it after, or justify it.
- sec_l2b:107–108: the abelianisation of SL_2(Z/4) is stated without proof.

### sec_l2c: NEEDS FIX (minor wording)

Faithful and checked:
- The new proofs of θ_2(R_2) = 1 and ψ_2(R_2) = i (sec_l2c:78–81) are correct and complete.
- Remark 11.6 is correct.
- Corollary 11.2, including its equivalence with Corollary 10.2 at level M, is correct.
- Remark 11.13(3), C(N) ∩ 2J_0(N)(Q) = 2C(N), is correct; it states only the rigorous part.
- t_k = t_1 is correct.
- All 2M1 and 2M2 items are applied.

**L2c-1 (minor).** sec_l2c:16–17: the (Yoo) sentence covers only 9 ∤ N.
- When 9 | N at N = 2M, Theorem 8.1 also uses (Yoo), because 2 ≡ 2 mod 3 divides N (sec_l3b:30, Remark 8.14(2)).
- Fix: add "and, if 9 | N, through Theorem 8.1".

Cosmetic: sec_l2c:76–77, 264, 268–269, 289 ("Statements of this kind are global" should be deleted) and 281–282.

### sec_l2d: NEEDS FIX (minor wording)

Faithful:
- All statements match [F]: 12.1 = Theorem 3, 12.2 = Corollary 7, 12.3–12.13 = Lemmas 2.1–3.5 and Proposition 4.1.
- The lem:idx2 Steps 1–6 corrections and the corrected splitting in 12.15(2) (marked not used) are present.
- B is the full preimage of a maximal subgroup, hence maximal in SL_2(Z/r^e).

**L2d-1 (minor).** sec_l2d:471–473, Remark 12.15(3) omits that at 4 | N and 9 | N, Theorem 8.1 itself uses (Yoo). Same fix as L2c-1.

Cosmetic:
- sec_l2d:149–150: the reason should be that (Z/2^a)^× has exponent 2.
- sec_l2d:152–153: the claim about Γ(16) is correct and marked not used, but goes beyond 2M2-m2; spell out the argument.
- sec_l2d:366–367: "give non-trivial elements" should read "can give".
- sec_l2d:346–347: the (H90) extension is not named.
- sec_l2d:310: the letter s is reused.
- sec_l2d:209: say that B is the full preimage.

### sec_final (J_0 part): FAITHFUL

- The proofs of Theorems C and A are the exact assembly.
- Remark 15.3(1) is supported (section 4).
- Remark 15.3(2) rests on Remark 6.8, which is correct.
- For Remark 15.3(3) I only spot-checked that the checker routines exist; I did not audit their coverage.

### sec_bib: FAITHFUL (accurate)

Cross-checked against Crossref, the arXiv API and the locally stored arXiv records: BM, CDT, Yoo2, Yoo3, Box, BGG, DEHMZ, DKSS, Oh1, Oh2, Yang, Yang2, Ling, Oda, OT, CES, Katz, DLS (De Leo–Stoll, IJNT 2026), CLN, Yin, GYYY, YY and Yoo1. The rest are standard and correct.

Cosmetic:
- [OT] lacks the series number "(4)".
- [Lig] has no page range.

## 4. Main statements and external inputs

**Theorem A** (sec_final:10–18)
- ℓ ≥ 5: [SELF_CONTAINED_SOURCE].
- ℓ = 3:
  - [D] for 9 | N;
  - [C] for N ∈ N_c;
  - (Yoo) when 9 ∤ N and N has a prime divisor ≡ 2 mod 3.
  - (Yoo) is also used inside Theorem 8.1 when such a prime divides N. This is stated correctly at sec_intro:75–77, sec_l3b:30 and sec_final:51–52, but incompletely at sec_l2c and sec_l2d (L2c-1, L2d-1).
- ℓ = 2:
  - [O] for odd N; [G] gives a first proof for odd prime powers, using Mazur;
  - [E] for N ≡ 2 mod 4;
  - [F] for 4 | N.

**The ℓ = 2 proof is independent of other primes.** None of the three ℓ = 2 sections uses Yoo, Mazur, Ohta, or an ℓ = 3 or ℓ ≥ 5 result:
- lem:R8 appears only in Section 9 (with Mazur) and in sec_l3b;
- the "Hecke relation at 3" in Proposition 12.13 Case B2 is T₃ acting on 2-power torsion;
- other primes enter only the assembled all-primes statements.

So sec_intro:92–96 and sec_final:53–56 hold.

**External inputs** are used as the sources use them:
- CDT Theorem 1.0.1;
- Mazur, with Ogg for the order;
- Yoo2 Theorem 1.4, used conservatively and consistent with the arXiv abstract;
- Ligozat / Newman / Ono 1.64;
- BGG and Box, in a remark only;
- Oort–Tate, Raynaud §2.1, Oda Corollary 1.3, Mumford, Milne 6.9;
- Eichler–Shimura (Shi, DS, KM, DR).

I did not check the classical theorem numbers against the original papers offline; they agree with the refereed sources.

## 5. Referee corrections

**Applied:**
- [reports 03–04] rev1 R1–R3 and M1, M4–M7; rev2 C1–C3, C5, C6;
- [reports 08–09] rev1 item 1, rev2 item 5;
- D2-1 to D2-6;
- [reports 12–13] rev1 and rev2;
- G2-1 to G2-9;
- [reports 23–24] R2-a to R2-e and C6 (but see H-1);
- all [reports 15–16] and [reports 17–18] items that concern the paper;
- 2M1-m1 to m7 and 2M2-m1 to m5 (m7 incomplete: L2c-1);
- 4N1-m1 to m11, 4N2-3, 4N2-4 and 4N2-6 (m1 incomplete: L2d-1).

**Not reflected:**
- [reports 08–09] rev1 correction 3 (I-1);
- [reports 05–06] rev1 correction 1 (L3-1);
- [reports 01–02] rev1 item 3 / rev2 C4 (L5-1).

**Partial or optional:**
- [reports 03–04] M2 is only partly applied (cosmetic).
- [report 14] S1–S3 are not applied; they were optional.

Checker and survey items do not concern the paper text.

## 6. Points for the author's note

- **The source map omits [THREE_PRIMARY_SOURCE]** (THREE_PRIMARY_PROOF.md, 1432a68f…). sec_l3b reproduces its Proposition 4, Lemmas 2.1–2.2, Steps A–C and Theorem 3. [THREE_PRIMARY_SOURCE] has two referee reports in [reports 05–06], both "ACCEPT WITH CORRECTIONS". Add it to the source list.
- **Note point 1 is slightly off.** bb28a763 and 9ee31461 differ in two hunks, not one; the second is a parenthetical in [G]'s revision notes. Neither hunk is mathematical.
- **[O] version.** [E] and [F] were refereed against [O] v1 (b064637f) and [G] bb28a763, but the paper uses [O] v4. The v1→v4 changes touch no lemma that [E] or [F] uses.
