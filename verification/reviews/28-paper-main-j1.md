
# Report 28: faithfulness of the J_1 part of "Rational torsion of modular Jacobians" (2026-11-18 UTC)

**Overall verdict: FAITHFUL, ACCEPT WITH MINOR CORRECTIONS.**
- Every J_1 statement and proof is derived from the four public J_1 proof copies with the same hypotheses. No step is dropped or weakened.
- The one overstatement is in two introduction sentences that call Theorem B a formal consequence of Theorem C. That is false at ℓ = p (fix I-1).
- One attribution sentence about Yang's question needs tightening (fix I-2).
- Lemma 14.6 and the cusp-orbit count in §14.1 are new material, not in any accepted source. I checked both and they are correct, but they still need a second review (flag F-1).
- Every referee correction that applies to the paper is reflected.
- The new checker passes, with byte-identical output under `-I` and `-I -O`.
- The paper rules are respected.

## 0. Hashes (all verified)

| file | sha256 |
|---|---|
| the public source package SHA256SUMS | f003c589b449d58d8fc90fa7b2498b861fcb06a5aa86722303325db82cad0da1 |
| torsion_modular_jacobians.tex / .pdf | 8d3adfef… / 4444f148… |
| sec_intro / sec_prelim / sec_roots / sec_hecke | b6538423… / 23ee281b… / 2d34fb08… / 658b07b9… |
| sec_j1 / sec_j1pp / sec_final / sec_bib | 215daabf… / 515469fa… / 80dc8bce… / 713f6911… |
| J1_MAIN_PROOF.md (v1) | 18bd16153794334a7e0c17855d3fba920d7fe03bc0ab909301fa961fca18f53b (4ab681d80fb5f1d6474a34cb5e56f05e42f03be9e48afb6dc60698c96c27c670) |
| J1_PRIME_POWER_PROOF.md / J1_NO_MAZUR_PROOF.md / J1_L3_PROOF.md | 34cf09fb89767f32823d5fd46a18c77230e26ff11a671c44e40d1d2c35dee5e2 / 0a6ec433ee962e1f5c0e2304cde590c22eb346d137b2e38287ea28ad2fe7a432 / d3ddb78f00846aafdaf949c8891bf8be0314c33252632c59d03c15cf33b0f192 |
| reports 23–24 | 90c1b225… / d947832a… |
| reports 25–26 | 978971ab… / 14490c18… |
| check_ppower_index.py (copy in a separate working directory) | cd4d70c6bbf80bec1822acb1aa804256ed995888265d37e9f6e7b3656cd652cb |
| shipped output = `run_I.txt` = `run_IO.txt` | 64433ec688d42fcdffc9bfb18063360e82785bcc7afe39b721ca4dbb596abc10 |
| `review_screen.py` (my own exact screen) | e64609c2ea49be38c26ac47438eb72b9319c6fc94d905e3828d66e4019e97b6d |
| review screen output = `screen_I.txt` = `screen_IO.txt` | a26479963551783083450671070c9c2639f3eb93db04289647dbeedf2126eda4 |

The PDF text (pdftotext) matches the .tex on every J_1 passage I compared.

## 1. Section-by-section verdicts

PDF numbering used below:
- **Section 13:** Thm 13.1, Cor 13.2, Lemmas 13.3–13.8, Prop 13.9, Lemma 13.10, Remarks 13.11, Remark 13.12.
- **Section 14:** Thm 14.1, Cor 14.2, Lemmas 14.3–14.8, Prop 14.9, Remarks 14.10.
- **Section 15:** Cor 15.1, Remarks 15.2.

### 1.1 Introduction, J_1 statements (sec_intro.tex) — NEEDS FIX (minor)

What is faithful:
- **Theorem B** (l. 26–30) is word for word CES Conjecture 6.2.2 (checked in the CES text), i.e. J1_MAIN_PROOF.md Cor. 3.
- **Ohta only at ℓ = p** (l. 32–34) is correct. ℓ = 2 is J1_MAIN_PROOF.md Thm 1 plus J1_NO_MAZUR_PROOF.md (no Mazur), ℓ = 3 is J1_L3_PROOF.md Thm T (no Ohta), and ℓ ≥ 5, ℓ ≠ p is J1_MAIN_PROOF.md Thm 1.
- **Theorem B′** (l. 43–46) is J1_PRIME_POWER_PROOF.md Cor. P1, with its hypothesis (B_ℓ) supplied by Thm 13.1.
- **Theorem C(iv)** (l. 69) is Thm 13.1 plus Thm 14.1.
- **Text after Theorem B′** (l. 48–52): the indices 2 at N = 49 and 25 at N = 121 match three things: [reports 25–26] rev1 (exact lattice), [reports 25–26] rev2 (independent modular symbols) and the new checker.
- **Earlier results:** C1, C6 and C7 are applied. "p ≤ 157 except 29, 97, 101, 109, 113 in [CES]" checked against the CES text; p = 29 [DKSS] against DEHMZ §4.6; 97, 101, 109, 113 [DLS] against the DLS abstract.

Issues:
- **I-1 (minor, overstatement).** l. 54 says "All three theorems are consequences of statements on functions", and l. 73 says "The passage from Theorem C to Theorems A, B and B′ is formal".
  - For Theorem B this holds only for ℓ ≠ p; the p-part is (Oh), not Theorem C(iv).
  - The paragraph names the (Yoo) exception for Theorem A but not the Ohta exception for Theorem B.
  - Fix: write "…Theorems A, B′ and the part ℓ ≠ p of Theorem B…", or add "(for ℓ = p Theorem B uses (Oh))".
- **I-2 (minor, attribution).** l. 110–112 cite "[DEHMZ, Remark 4.20] for the levels 20 and 21" as instances answering Yang's question ("when these are the only rational cusps").
  - At N = 20 Yang's hypothesis fails: X_1(20) has the rational cusps [1,10] and [3,10], which do not lie above ∞ (my screen S1).
  - At N = 21 the hypothesis holds: only the 6 cusps above ∞ are rational (S1). Yang's Table 1 gives |C^∞(21)| = 182, while DEHMZ Thm 4.13 / Table 2 give J_1(21)(Q)_tors = [364].
  - So the negative answer was already available at N = 21. Fix: credit N = 21 explicitly and drop N = 20, or say that at N = 20 there are further rational cusps.
- **O-0 (optional).** The abstract's "All results are obtained by one method" could read "All results proved here are obtained by one method".

### 1.2 Section 2, J_1 parts (sec_prelim.tex) — FAITHFUL

- **Model, l. 56–70 (P2-5).** The μ_N-model of X_1(p^a), and its cusp-compatible isomorphism with the (E, P)-model, is J1_MAIN_PROOF.md §1.1 extended to N = p^a. Optional: cite a reference for general N; Ohta cites Gross, p. 465.
- **(Maz)** has the exact statement with Ogg credited for the order (R2-d), as requested.
- **(Oh)** cites "[Oh1, Theorem I, Theorem 3.4.1]" and says it is used only for ℓ = p. Verified in Ohta's text (JMSJ 65 (2013), 733–772):
  - Ohta fixes "a prime number N ≥ 5".
  - Theorem I: J_1(N)(Q)[p^∞] = C_0[p^∞] for every odd prime p, in the model where the 0-cusps are rational.
  - Theorem 3.4.1: J_μ(N)(Q)[p^∞] = C_∞[p^∞]. Here C_∞ is the group of degree-0 classes supported on the ∞-cusps of X_μ(N), which are rational; this is the paper's C^∞(p).
  - C2 is applied.

### 1.3 Section 4, J_1 parts (sec_roots.tex) — FAITHFUL

- Lemma 4.2 is level-free and covers J1_MAIN_PROOF.md Lemma 3.1, the twisted versions J1_NO_MAZUR_PROOF.md §1(3) and J1_L3_PROOF.md (4) (via A^tw and 𝒱, which contains the products of the E_k), and J1_PRIME_POWER_PROOF.md §1.4.
- Remark 4.3(4) covers g∘T ≠ g, which is needed in Prop 13.9.
- Lemma 3.1 (in sec_patterns) uses the ring R and Shimura Thm 3.52, as J1_PRIME_POWER_PROOF.md §1.4 does.

### 1.4 Section 5, J_1 parts (sec_hecke.tex) — FAITHFUL

- Lemma 5.1(a) uses the v2 proof (transposed correspondence).
- **(ES):** the derivation is written out in the text, with "compare [Oh1, (1.2.7)]" (R2-c). (1.2.7) in Ohta is w_ζ^{-1} T(l) w_ζ = T(l)⟨l⟩^{-1}, so the reference fits.
- Lemma 5.2 = J1_MAIN_PROOF.md Lemma H, with the same hypotheses.
- (FG), (DU), (L1), (L2) carry C6, R2-a and R2-b.
- **O-1 (optional wording, l. 96–97).** "For each of the other r subgroups the quotient is (E^{(1/r)}, V∘φ)": in characteristic r an ordinary E has only two subgroup schemes of order r. J1_MAIN_PROOF.md's wording, "ker V counted r times", is more precise.

### 1.5 Section 13, J_1(p) (sec_j1.tex) — FAITHFUL

I re-derived every lemma against its source.

| paper | source |
|---|---|
| l. 6–13: the three groups C^∞ ⊆ C^rat ⊆ C_1(p)(Q) | C3 |
| Thm 13.1 / Cor 13.2 | J1_MAIN_PROOF.md Thm 1 / Cor 2, extended to all ℓ ≠ p by J1_NO_MAZUR_PROOF.md and J1_L3_PROOF.md |
| Text after (Y): reduction of Yang's Cor. 3 for odd level | [reports 25–26] rev2 M2(2); matches Yang's own Prop. 2 |
| Lemma 13.3 | J1_MAIN_PROOF.md Lemma 5.1 + J1_L3_PROOF.md Lemma 3.1(a) |
| Lemma 13.4 | J1_MAIN_PROOF.md Lemma 5.2 |
| Lemma 13.5 | J1_L3_PROOF.md Lemma 3.1(b), with the sign v_3 = u_μ^{-1} (L-2) |
| Lemma 13.6 | J1_MAIN_PROOF.md Lemma 5.3 |
| Lemma 13.7 | J1_MAIN_PROOF.md Lemma 7.1 + J1_NO_MAZUR_PROOF.md §1 + J1_L3_PROOF.md §1 |
| Lemma 13.8 | J1_NO_MAZUR_PROOF.md (4) + J1_L3_PROOF.md (5), with "up to a constant" dropped (J1_NO_MAZUR_PROOF.md(1)) |
| Prop 13.9 | J1_NO_MAZUR_PROOF.md Prop N + J1_L3_PROOF.md Prop 2.1 |
| Lemma 13.10 | J1_MAIN_PROOF.md Lemma D + J1_L3_PROOF.md Lemma 4.1 |
| Paragraph after Lemma 13.10 | L-3 (no elliptic points) |
| Remarks 13.11(2), (3), (4) | C6, R2-f, C4/N-4 |
| Remark 13.12 | R2-d |

Notes:
- Lemma 13.5: I re-did b_μ ≡ p/3 mod 1 and checked it exactly for 93 primes below 500 (S3, with a wrong-sign control).
- Lemma 13.7: part (d) holds for all p ≥ 5 (J1_L3_PROOF.md(3)).
- Lemma 13.10: Step 4 at ℓ = 2 now uses the perfectness argument of J1_NO_MAZUR_PROOF.md/J1_L3_PROOF.md rather than J1_MAIN_PROOF.md's ε-argument. Both are valid.
- Remark 13.11(3) says Steps 4 and 5 both fail at ℓ = p. That is accurate, since Step 5 uses ℓ ≠ p.

### 1.6 Section 14, J_1(p^a) (sec_j1pp.tex) — FAITHFUL (flag F-1; optional O-2, O-3)

**DEHMZ wording (l. 10–14).** I checked the labels against the DEHMZ arXiv source. Its environments share the subsection counter, so the numbers below are the arXiv numbers; I did not compare with the published (ANT) pagination.
- Def. 4.7 / 4.8: Cusp_Q and Cl^c_Q = Cusp^0_Q / principal divisors. So C^rat(N) is exactly Cl^c_Q X_1(N).
- Prop. 4.11: Cl^c_Q = (Cl^c)^G for N ≤ 55.
- Thm. 4.13: Cl^c_Q X_1(N) = J_1(N)(Q)_tors for N ≤ 55, N ≠ 54.
- Conj. 4.15: "For any integer N, Cl^c_Q X_1(N) = J_1(N)(Q)_tors".
- Remark 4.20: levels 20 and 21.
- Table 2: 25 → [227555] and 49 → [7, 52367710906884085342].

**Correspondence with J1_PRIME_POWER_PROOF.md:**
- Thm 14.1 / Cor 14.2 = J1_PRIME_POWER_PROOF.md Thm P / Cor P1. The extra equality with C_1(p^a)(Q) is formal.
- §14.1 = J1_PRIME_POWER_PROOF.md §1. Lemma 14.5 = J1_PRIME_POWER_PROOF.md Lemma 2.1.
- Lemma 14.7 = J1_PRIME_POWER_PROOF.md "Lemma 3.1", renamed (J1_PRIME_POWER_PROOF.md(3)).
- Lemma 14.8 = J1_PRIME_POWER_PROOF.md Lemma D′ with P2-2 and P2-3; I re-derived Steps 1–6.
- Proof of Thm 14.1 = J1_PRIME_POWER_PROOF.md §4.

**Prop 14.9 and Remarks 14.10:**
- The values match the rev1 and rev2 tables, DEHMZ Table 2 (C^rat at 25 and 49) and Yang2 Table 1 (C^∞(25) = 5·71·641; C^∞(49) = [7, 26183855453442042671] of odd order 7^3·113·2437·1940454849859).
- The direct proof of the order-2 point at 49 is correct: η(z)/η(49z) satisfies (Lig), has divisor 2((0)−(∞)), and equals u_{(1,…,1)} (q-exponent −2). With genus 1, degree 21 and π_*π* = 21, the class of Z_0 − Z_∞ has order exactly 2 (screens S4, S5).
- Yang's question (1) is quoted exactly from [Yang2, §1].
- Remarks 14.10(2) and (3) are correct.

**F-1 (flag, not a fix): new material.** None of these is in an accepted source. All three are used only for Prop 14.9 and Remark 15.2(2), not for Theorem B′.
- **Lemma 14.6** (l. 132–149) writes out the [reports 25–26] rev1 §3.8 argument. It adds the step m′ ∈ Λ_N: the order Σm′/12 at [0,1], and integrality of the q-exponent. I checked it; it is correct.
- **The orbit count in §14.1** (l. 53–60, 1 + (N−1)/2 orbits). J1_PRIME_POWER_PROOF.md gives only the Galois action g_t. I checked it by hand and by brute force (S1) for N = 5, 7, 11, 13, 25, 49, 121, 125: orbit sizes, rational cusps = [x,0], and k = 1 + (p^{a−1}−1)/2.
- **The direct proof of the order-2 point at 49.**

Under the two-review rule a second reviewer should cover these three items.

**Optional items:**
- **O-2.** In Remark 14.10(1) (l. 302–306), mention N = 21 as in I-2. Also, "and Corollary 14.2" in the first sentence is unnecessary: Prop 14.9(b) alone gives the point.
- **O-3.** The index 25 at N = 121 rests only on an exact computation that is not in the paper and has no published cross-check. A data-availability sentence pointing to the repository is the authors' decision.

### 1.7 Section 15, J_1 parts (sec_final.tex) — FAITHFUL

- **Proof of Theorem B:** this is C2. It cites [Oh1, Thm 3.4.1] in the paper's model, with C_∞ = C^∞(p), and Thm I in the other model.
- **Cor 15.1 (C3):** DLS (1.1) is C^{Gal} ⊆ J_tors and (1.2) is C_Q ⊆ C^{Gal} (checked in the DLS text); both become equalities.
- **Remark 15.2(2):** the p ≤ 113 claim is covered by check_cuspidal.
- **Remark 15.2(3):** it claims only what the checkers cover:
  - Lemma 13.7(d) for n = 2 with p ≤ 13 (check_groups);
  - n = 8 and n = 9 at p = 5, 7 (check_nomazur gives homs [2,4,4]; check_l3 gives [3,3]);
  - the vacuous H6 check is not claimed.

### 1.8 Bibliography, J_1 entries (sec_bib.tex) — FAITHFUL

- Checked against the downloaded copies: CES, Oh1, DEHMZ, Yang2 (arXiv v1 labels), DLS, CLN (arXiv record: Chi, Liu, Nie, "On the Manin constant"), and Yin (title as in CLN's bibliography).
- The other J_1 entries are consistent with J1_MAIN_PROOF.md §11. Every J_1 entry is cited.

## 2. Referee corrections

| item | where reflected | status |
|---|---|---|
| C1–C4, C6, C7 | see §1 above | done |
| C5, R2-g | checker items; Remark 15.2(3) honest | done / n/a |
| R2-a…R2-f | (DU), Lemma 5.3, §5.3, (Maz) and Remark 13.12, (CDT), Remark 13.11(3) | done |
| P2-1…P2-6 | §14 intro, §14.5, Remarks 14.10, Lemma 14.8 Steps 3/5, §14 l. 27–29, §2.2, new checker | done |
| N-1…N-3, L-1 | checker documentation (not in the paper) | n/a |
| N-4, L-2, L-3 | as for the paper | done |
| [reports 25–26] rev2: J1_PRIME_POWER_PROOF.md(1)–(5), J1_NO_MAZUR_PROOF.md(1)–(2), J1_L3_PROOF.md(1)–(3) | as for the paper | done |

## 3. Checker

- **Runs.** `check_ppower_index.py` (cd4d70c6…) was copied to a separate working directory and run with Python 3.12.10, under `-I` and under `-I -O`. Both exit 0 in about 0.87 s and print RESULT: PASS.
- **Output.** The two outputs are byte-identical (64433ec6…) and equal the shipped output.
  - N = 25: C^rat = C^∞ = [227555].
  - N = 49: C^rat = [7, 52367710906884085342], C^∞ = [7, 26183855453442042671], quotient Z/2.
  - N = 121: quotient Z/25.
- **Audit.**
  - It uses the standard library only, with no assert, no float, and is deterministic. It exits 1 on failure. A failed Smith form would raise a KeyError, which still exits 1 but not gracefully.
  - It asserts the N = 49 value (P2-6).
  - The negative controls N1–N3 are non-vacuous.
  - It assumes rather than checks three inputs: Yang's order formula, the orbit structure, and the completeness of Λ_N (Lemma 14.6).
- **My screen.** `review_screen.py` is exact and passes, with identical output under `-I` and `-I -O`. It covers:
  - S1: cusp orbits at N = 5, 7, 11, 13, 25, 49, 121, 125, plus 20 and 21;
  - S2: Lemma 14.3 on all cusps at 25 and 49 for r = 2, 3;
  - S3: the sign in Lemma 13.5 and the exponent in Lemma 13.4;
  - S4: the 49 witness;
  - S5: the factorisations.

## 4. Paper rules

- The .tex and the PDF text contain no process history and no mention of reviews, referees, agents, tools, software, checkers, versions or local paths.
- A word check gives 0 matching lines in every .tex file and in the PDF text.
- The only placeholder is "[Authors to be decided]", which is the authors' decision.

## 5. Requested changes

- **I-1 (minor):** intro l. 54 and l. 73 should exempt the ℓ = p part of Theorem B.
- **I-2 (minor):** intro l. 110–112 should credit N = 21 and drop or qualify N = 20.
- **Optional:** O-0 (abstract), O-1 ((ES) wording), O-2 (Remark 14.10(1)), O-3 (data availability).
- **Flag F-1:** Lemma 14.6, the orbit count in §14.1 and the direct proof in Prop 14.9(b) are correct but new; they need a second review.

The supporting files are:
- `check_ppower_index.py`
- `run_I.txt`
- `run_IO.txt`
- `shipped_out_check_ppower_index.txt`
- `review_screen.py`
- `screen_I.txt`
- `screen_IO.txt`
- `paper_layout.txt`
- `paper_raw.txt`
