# Report 31: v1 → v2 of "torsion_modular_jacobians", J_1 part (Sections 13–15) and main statements

**Overall verdict: ACCEPT WITH MINOR FIXES.**
- Every [report 28] and F-1 item is fixed, and every new mathematical sentence in Sections 13–15 is correct.
- The statements of Theorems A, B, B′, C and of all 20 numbered results in Sections 13–15 are the same as in v1.
- One fix is required (D-1, attribution only): rewriting the §14.2 definition paragraph split a sentence, so the order formula (14.5) lost its source [Yang, Lemma 2].
- No J_1 argument uses Corollary 4.5.

## 1. Hash check

- `sha256sum -c SHA256SUMS` in the v2 package: all 21 entries OK, exit 0. SHA256SUMS itself is d6e5843b…afc19, as stated.

| file | sha256 |
|---|---|
| v2 main tex | b0e7f8ea…e053 (as stated) |
| v2 sec_j1pp | 78bac4e5554f9d30f095a3758523f27f642b9fa2ccc15bd4966d4b10b8046930 |
| v2 sec_j1 | 6df68109… |
| v2 sec_intro | 9b30484b… |
| v2 PDF | 7b4294d5… |
| v1 main tex | 8d3adfef… (as stated) |
| v1 sec_j1pp | 515469fa… (as stated) |
| sec_final (v1 = v2) | 80dc8bce… |
| DIFF_v1_v2.patch | 0a4977df… |

- DIFF_v1_v2.patch is byte-identical to a fresh `diff -u` of the public source package against the v2 package. Every .tex file changed except sec_final.tex.
- The PDF text contains all the new J_1 passages. Statement numbers are as in v1, plus the new Remark 4.6.
- Input reports: [report 27] 1633156a…, [report 28] a11d6921…, F1 29d1bace….

## 2. Item table

| item | v2 location | verdict | note |
|---|---|---|---|
| [report 28] I-1 | sec_intro 54–56, 76–79; abstract (main tex 78, 88–90) | FIXED | ℓ = p is Ohta's theorem, "not obtained from Theorem C". Consistent with sec_final 20–27, Rem. 13.11(3), Rem. 15.2(1). |
| [report 28] I-2 | sec_intro 128–132 | FIXED | N = 21 credited with correct values; N = 20 qualified (§3.5). |
| [report 28] O-0 | main tex 83 | FIXED | Optional nit OPT-3. |
| [report 28] O-1 | sec_hecke 97–102 | FIXED | Only other subgroup scheme of order r is ker V, counted r times. |
| [report 28] O-2 | sec_j1pp 312, 320–325 | FIXED | |
| F-1 R1 | sec_j1pp 104–108, 151, 307–308 | FIXED | Exponent formula and η(z)/η(49z) = u_m are now exact. Side effect: D-1 (attribution, not mathematics). |
| F-1 O1 | sec_j1pp 153 | FIXED | |
| F-1 O2 | sec_j1pp 159–161 | FIXED | |
| F-1 O3 | sec_j1pp 155–157 | FIXED | |
| F-1 O4 | sec_j1pp 55–58 | FIXED | |
| F-1 O5 | sec_j1pp 303–306 | FIXED | |
| F-1 O6 | sec_j1pp 312, 316 | FIXED | |
| [report 27] M-1 (J_1 part) | sec_roots 138–160 | FIXED; no J_1 use | See below. |

On M-1:
- `cor:patzero` is not cited in any J_1 file, nor in sec_final, sec_intro, sec_hecke, sec_prelim or sec_patterns.
- J_1 uses only Lemma 4.2 with r = p (sec_j1 247, 282; sec_j1pp 198). That case is unchanged and needs no eigenfunction hypothesis.
- The characters J_1 needs come from Lemma 13.8, from Step 1 of Prop. 13.9 and Lemma 13.10, and from Step 1 of Lemma 14.8.

## 3. New text in the J_1 sections (derived first, then compared): all CORRECT

**3.1 Representatives, E_g, u_m (sec_j1pp 101–119).**
- B(x+1) = B(x) + 2x and (1 − q^{−g})/(1 − q^g) = −q^{−g} give E_{g+N} = −E_g; likewise E_{−g} = −E_g, so E_{N−g} = +E_g.
- So another choice of representatives changes E_g, and hence u_m, only by a sign.
- For 0 < g < N every factor is 1 − q^n with n ≥ 1; with 1 ≤ g ≤ (N−1)/2 the leading coefficient of u_m is +1.
- (14.4) is insensitive to signs; through the remark after (Y) it reduces to [Yang, Cor. 3].
- The indices 1, 2 and p^{a−1} used in Lemma 14.5 lie in the fixed range.

**3.2 Lemma 14.6.**
- With fixed representatives the leading exponent is b = S₂/(2N) − S₁/2 + N·S₀/12, term by term.
- b is an integer because u_{m′} is Γ_1(N)-invariant and T ∈ Γ_1(N). With 12 | S₀ this gives N | S₂.
- Parenthetical on [0,1]: K = (S₂ − N·S₁)/2 is an integer, and b ≡ ((N+1)/2)·S₂/N + N·S₀/12 mod 1. Since gcd(N, 12) = 1, b ∈ Z ⇔ (N | S₂ and 12 | S₀). Checked over all residue pairs for 19 levels up to 343, and on random vectors. Controls with 6 | S₀ or p | S₂ fail, as they should.
- Surjectivity: (K), as stated at sec_prelim 89–91, makes a principal divisor defined over Q the divisor of some f ∈ F_Γ^×. A cuspidal one gives f ∈ U¹(N), so f = c·u_m. Combined with injectivity, this is an isomorphism.

**3.3 Orbit count (sec_j1pp 53–63).**
- A cusp is ±(x mod d, d·y₁) with x ∈ (Z/d)^× and y₁ ∈ (Z/(N/d))^×; g_t fixes x and moves y₁ through all units mod N/d.
- For d > 1, x ≢ −x mod d, so the sign never identifies two pairs with the same x. For d = 1 the sign merges y with −y (left implicit in the text, which is fine).
- Hence 1 + (N−1)/2 orbits, the rational cusps are the [x,0], and k = 1 + (p^{a−1} − 1)/2.
- Brute force by union-find for N = 5 … 343 confirms each clause; negative controls fail as they should.

**3.4 Pushforward argument and the η identity at 49.**
- Every rational cusp lies above ∞, so π_* (defined on classes via the norm) kills C^∞(49).
- π_*(Z₀ − Z_∞) = 21((0) − (∞)), whose class is [(0) − (∞)] ≠ 0 because X₀(49) has genus 1. The argument no longer depends on the Smith normal form computation.
- For m = (1,…,1): Σm = 24 and Σg² = 4900 = 49·100. The residues ±1,…,±24 cover every nonzero class, so u_m = q^{−2}∏_{49∤n}(1 − q^n) = η(z)/η(49z).
- This was checked exactly as an integer power series up to q^700, and div(u_m) = 2(Z₀ − Z_∞) follows from (14.5).
- Control: with representative 50 in place of 1 the product is −η(z)/η(49z) and the naive exponent is −1. So R1 was needed.

**3.5 Remark 14.10(1) and intro 125–133 (N = 21, N = 20).**
- N = 21: exactly 6 rational cusps, all above ∞. This agrees with [DEHMZ, Lemma 2.8] level by level and with "the 6 rational cusps" of [DEHMZ, §6.2].
- Yang2 Table 1, row 21: "2 · 7 · 13, cyclic", so |C^∞(21)| = 182.
- DEHMZ Table 2, row 21: [364]. DEHMZ §6.2 says "Differences of the rational cusps only generate the subgroup of order 364/2", and Remark 4.20 points to §6.2.
- Yang's hypothesis ("images in J_1(N) rational") is equivalent to "rational cusps" here, since the genus is 5.
- N = 20: the rational cusps [1,10] and [3,10] lie above 1/10, not above ∞. DEHMZ Remark 4.20 gives [20] versus [60].
- Rows 25 and 49 of both tables match Prop. 14.9; |C^∞(49)| = 7³·113·2437·1940454849859 is odd.
- Question (1) is quoted exactly.

**3.6 Section 13 (u_m defined only up to sign): verified.**
- Everything Section 13 uses is unchanged by a constant ±1: unit parts and patterns, divisors and orders, Λ (only k² mod p), invariance and the characters θ_m, membership in U¹(p) and F₁(p), and the constants c.
- The representative-dependent exponent formula appears only in Lemmas 13.4 and 13.5, which use the explicit indices 1 and 2 in (0, p).
- Checked for all primes 5 ≤ p ≤ 113 and every representative in [−3p, 3p].

## 4. Main theorems and abstract

- **Statements unchanged.** Theorems A, B, B′, C and all 20 numbered results of Sections 13–15 are byte-identical to v1. In shared sections the only changed statements are Lemma 4.2 (how the r = 1 hypothesis is read), Corollary 4.5 (M-1) and Lemma 5.2 (equivalent rewording).
- **ℓ = p of Theorem B.** It is attributed to Ohta at intro 34, 54–56 and 76–79, abstract 78 and 88–90, Remark 13.11(3), the proof of Theorem B and Remark 15.2(1). Nowhere is it presented as formal.
- **Outside inputs.** They are named: (CDT), (ES)/(FG)/(DU), (MD), (Y) [Yang], Schur multiplier [Hup], (K), (recip), [DS 3.8.3], (Lig), (Oh). The exception is (14.5) (D-1).
- **Prop. 14.9.** It rests on an exact computation that is not in the paper. This is [report 28] O-3, not requested; it is the authors' decision.
- **Agreement with Sections 13–15.**
  - Theorem B = Cor. 13.2 + (Oh).
  - Theorem B′ = Cor. 14.2.
  - Theorem C(iv) = Thms 13.1 and 14.1.
  - The claim "strictly larger at 49 and 121" (intro and abstract) = Prop. 14.9(b), (c).
  - "Formal" for the ℓ ≠ p part of Theorem B uses Lemma 2.2 plus the three-line Lemma 13.6. That is acceptable and unchanged from v1.

## 5. Unintended changes

**J_1 files and main tex, hunk by hunk.**
- sec_j1 (2 hunks): `\texorpdfstring` only.
- sec_j1pp (9 hunks): each hunk maps to an item (titles, O4, R1, O1–O3, O5, O6, O-2, I-2). The one wording change in Remark 14.10(1) ("This also answers in the negative" → "This is a negative answer") does not change content.
- sec_final: unchanged.
- sec_intro: the J_1 hunks are I-1 and I-2. The J_0 paragraphs ([report 27] items) were not audited.
- main tex: title wrappers and the abstract (O-0, I-1).

**Shared text used by J_1.**
- Lemma 4.2: only the r = 1 reading changed.
- Lemma 5.2: the reworded hypothesis is equivalent, because r ∤ level already forces an odd level when r = 2.
- (ES): O-1.
- Lemma 3.1(a): "cusp form" is correct.
- (CDT): the remark on q^{1/2} is harmless.
- Bibliography: cosmetic.

None of these changes the mathematics without an item to justify it.

**D-1 (attribution).**
- In v1, (14.4) and (14.5) sat inside the sentence "By [Yang, Corollaries 2, 3, Lemma 2] ([Yang2, Propositions 1–3]), …".
- In v2 that sentence ends at sec_j1pp 104, so its citation covers only [Yang, Cor. 2] facts. (14.5) at 112–116 now has no source; it is [Yang, Lemma 2] = [Yang2, Prop. 3], checked in the text copy.
- (14.5) is used in Lemma 14.6, in (14.6) and in Prop. 14.9.

## 6. Checkers

All use Python 3.12.10, standard library only, no assert. They fail closed and give byte-identical output under `-I` and `-I -O`. Commands are run in a separate working directory:

| command | result | sha256 |
|---|---|---|
| `python3 -I deltaB_check.py` | PASS (286 checks, 68 negative controls), exit 0 | script 831b6cc9…; output bbc158c9… |
| `python3 -I deltaB_mutation.py "$PWD"` | 9 of 9 injected errors detected, each mutant exits 1 | script fcd0720a…; output 4c123500… |
| `python3 -I deltaB_tables.py <yang2.txt> <dehmz.txt>` | PASS (16 checks, 2 negative controls) | script 47fb0610…; output 6e4bbf78… |
| `stmt_screen.py` (compares numbered statements v1/v2) | — | e010b423… |

The table inputs are yang2.txt (b0386471…) and dehmz.txt (e639b0c7…).

Re-run of the F-1 checkers (files unchanged on disk). Each exits 0, its output is identical under `-I` and `-I -O`, and the output hashes equal those in the F1 report:

| checker | result | output sha256 |
|---|---|---|
| `check_orbits.py` | PASS (120 checks) | 1d890dc7… |
| `check_units.py` | PASS (118 checks) | 577ae996… |
| `check_x1_49.py` | PASS (30 checks) | 2b806f22… |

## 7. Fixes

**Required (minor)**
- **D-1** (sec_j1pp 103–116): attach the sources again. For example: "… invariant under Γ_1(N) if (14.4) [Yang, Corollary 3] …; and by [Yang, Lemma 2] ([Yang2, Proposition 3]) the order of E_g … is (14.5)". Keep [Yang, Cor. 2] ([Yang2, Prop. 1]) on the first sentence.

**Optional**
- **OPT-1** (sec_j1 30–45): note that u_m is defined up to sign, which no statement depends on. Alternatively fix 1 ≤ k ≤ (p−1)/2 as in §14.2.
- **OPT-2** (sec_intro 130; sec_j1pp 322): add [DEHMZ, §6.2], where the index 2 at N = 21 is stated explicitly.
- **OPT-3** (main tex 83): Prop. 14.9 is proved by exact computation, not by "one method". "All torsion theorems proved here" would be literally accurate.
- **Carried over:** [report 28] O-3 (data availability for the index 25 at N = 121) is still open and is the authors' decision.

## 8. Overall verdict

**ACCEPT WITH MINOR FIXES.** All items are fixed, the new J_1 mathematics is correct, and nothing in it introduces an error. The one required change is to restore the attribution for (14.5) (D-1).
