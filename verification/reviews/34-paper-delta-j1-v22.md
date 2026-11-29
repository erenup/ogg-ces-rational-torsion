# Report 34: deltaB-v2.2

**Overall verdict: ACCEPT.** Appendix A is correct and describes the computation completely, and every number it quotes is confirmed by my own exact code. Nothing outside the appendix, the `\appendix`/`\input` lines and the pointer clause has changed.

## 1. Hashes
- `sha256sum -c SHA256SUMS` in the v2.2 package: all 26 entries OK, exit 0.
- SHA256SUMS is ace20ff1…36682, main tex de3bdb60…019d, sec_appendix a9268cc8…ddcc, as stated.

## 2. The appendix is exact and complete: verdict CORRECT
I derived each step myself; a reader can reproduce the three levels from the text alone.
- **Generators.** The image (1,1) of e_1 has order 12N, so Λ_N has index 12N.
  - b_1 = 12N·e_1 and b_g = e_g − c_g·e_1 all lie in Λ_N (Σm = 1 − c_g ≡ 0 mod 12; Σg²m = g² − c_g ≡ 0 mod N).
  - They span a lattice of determinant 12N, so they form a basis.
  - By Lemma 14.6 the divisors of the u_{b_i} form a basis of P.
- **Orbits.** There are n+1 orbits, as listed:
  - Z_0, the p(p−1)/2 cusps with d = 1;
  - Z_1, …, Z_{k−1}, each of p−1 cusps with d = p and x′ ≡ ±x mod p;
  - the p(p−1)/2 rational cusps [x,0].
  - Brute force confirms this at N = 25, 49 and 121.
- **(A.1).** It is (14.5) at d = 1, p and N. The order is constant on each orbit: I checked every pair (x,y) of every cusp.
  - The example row of b_1 (N; p(6x² − 6px + p²); 6x² − 6Nx + N²) is correct.
- **Matrices.** D_N is n × (n+1) and every row has degree 0.
  - C^rat ≅ Z^n/Z^n·M_N, because the last orbit has size 1.
  - pr(P) is the row span of the first k columns, which equals the row span of H_N.
  - Since H_N is nonsingular, the rows of (0 R′_N) form a basis of P ∩ Div(rational cusps), which gives C^∞ ≅ Z^{n−k}/Z^{n−k}·R_N.
  - Also |det M| = |det H|·|det R|, and the result does not depend on the basis.
- **Check (3).** The formula is the correct specialisation of [Yang2, Thm A] (text copy, ll. 457–476) at N = p²:
  - L(p) = p − 2;
  - for every non-principal χ mod p², χ_f(p) = 0, so the Euler factor is 1 and B_{2,χ} = B_{2,χ_f} by Yang2's relation (9);
  - the range "N ≤ 100" matches the title of Table 1.
- **Pointer to the named script.** `check_ppower_index.py` does compute the Smith forms of M_N, H_N and R_N: I read its structure, and its output equals the shipped output.

## 3. The quoted numbers: all CONFIRMED
My checker `paper_j1/v22_check.py` recomputes everything from scratch. It uses only the standard library, no assert and no author code, and fails closed.

**What it recomputes:**
- cusps by union-find, and orbits from the Galois action;
- D_N from (14.5);
- its own row reduction, Bareiss determinants, and a diagonalisation over Z/|det| with gcd/lcm normalisation;
- Yang's Theorem A as a circulant determinant over the even characters;
- [Z^k : pr(P)] by a second route that avoids the row reduction.

**Confirmed values:**
- Sizes 12/3/9, 24/4/20 and 60/6/54.
- The invariant factors of M_N, H_N and R_N in the table, and the 81-digit ν.
- Check (1): the ranks.
- Check (2):
  - |det M_25| = |det R_25| = 227555 = 5·71·641, and |det H_25| = 1;
  - |det R_49| = 183286988174094298697 = 7³·113·2437·1940454849859, with 1940454849859 prime by trial division, and |det H_49| = 2;
  - |det R_121| = 11⁵·ν and |det H_121| = 25;
  - the 5-adic valuations are 1 and 3.
- Check (3): Yang's formula equals |det R_N| at 25, 49 and 121. It also equals |C^rat| at the prime levels 11, 13, 17, 19 and 23, which I used as controls.
- Check (4):
  - pr(P) is Z³ at 25;
  - at 49 it is the even-sum lattice;
  - at 121 it is {v : 20v₀ + 16v₁ + 6v₂ + 11v₃ + 21v₄ + v₅ ≡ 0 mod 25}, of index 25;
  - Z_0 − Z_∞ has order 5, and each Z_x − 10[1,0] (1 ≤ x ≤ 5) generates.
- Check (5): u_{(1,…,1)} has exponent (1−N)/24 and divisor ((N−1)/24)(Z_0 − Z_∞), with factors 1, 2 and 5.

**Runs:**
- RESULT: PASS, 76 checks and 20 negative controls, exit 0.
- The output is byte-identical under `-I` and `-I -O` (5902b57c…).
- The negative controls cover: c_g ≡ g instead of g², d = N in the Z_x formula, deleting the wrong column, p^{p−1} in place of p^{p−2}, including the principal character, a wrong λ, |det H_121| = 5, and ν + 1.
- `v22_mutation.py`: all 9 injected errors are detected, with identical output under both flags.
- v22_check.py is 7ea6dd59…; v22_mutation.py is e8af5e77…; the mutation output is 3a128905….
- The author's two scripts were run for status only and reproduce their shipped outputs. No number above depends on them.

## 4. Changes elsewhere: NONE beyond the appendix
- The regenerated diff equals DIFF_v21_v22.patch.
- Fifteen .tex files are byte-identical to v2.1; sec_appendix.tex is new.
- The main tex minus the two lines `\appendix` and `\input{sec_appendix}` equals v2.1.
- sec_j1pp minus ", as described in Appendix~\ref{app:ppindex}" equals v2.1 after whitespace normalisation.
- `stmt_screen_all.py`: all 136 environments (116 theorem-like plus 20 remarks) are unchanged. The appendix has no theorem-like environments; it adds only the labels app:ppindex and eq:appdiv.

## 5. Build: CLEAN
- Three pdflatex passes in `the separate build directory`, with no shell escape.
- 0 errors, 0 warnings, 0 undefined references, 0 overfull boxes, 5 underfull boxes.
- 76 pages, 833013 bytes, the same as the shipped PDF.
- The text extracted from my rebuild is identical to that of the shipped PDF. The file hashes differ (5dbf8e31… against 3c7f7f99…), which is normal since the PDF embeds a timestamp.
- ν reads back correctly from the PDF, and "Appendix A" and "(A.1)" resolve.

## 6. Fixes
- **Required:** none.
- **Optional:** in check (3), say that [Yang2, Thm A] is Yu's formula, as Yang2 does. The data-availability sentence names no repository; that is the authors' decision.

## Overall verdict: ACCEPT
