# Report 33: revision v2 → v2.1, deltaB items

**Overall verdict: ACCEPT.** D-1 and OPT-1 to OPT-3 are all fixed. No statement and no mathematics changed beyond these items.

## Hash check
- `sha256sum -c SHA256SUMS` in the v2.1 package: all 21 entries OK, exit 0. SHA256SUMS is faf038e7…4cf82493, as stated.
- Main tex is c7c4d283eb0eb269776ae2d0e4e61c89c72855db4231b464858c686f446242a5; the PDF is 08b69699….
- DIFF_v2_v21.patch (21046981…) is byte-identical to a fresh `diff -u` of the v2 package against the v2.1 package.
- Eight files changed: sec_intro, sec_j1pp, sec_j1, sec_l2a, sec_l2b, sec_l2d, sec_roots and the main tex, in 11 hunks. The other 9 .tex files are byte-identical to v2.
- The author counts 13 hunks; that counts edit sites, since two hunks contain more than one edit.

## Items

| item | v2.1 location | verdict | note |
|---|---|---|---|
| D-1 | sec_j1pp 103, 108, 113–114 | FIXED | Each fact now carries its own source; see below. |
| OPT-1 | sec_j1 57–60 | FIXED | New paragraph: another choice of representatives changes E_k and u_m only by a sign, and no statement depends on it. The q-exponent is computed only in Lemmas 13.4 and 13.5, with the indices 1 and 2. This matches my earlier check of Section 13. |
| OPT-2 | sec_intro 131–132; sec_j1pp 324 | FIXED | "[DEHMZ, Theorem 4.13, Table 2, Remark 4.20, §6.2]". Subsection 6.2 of the DEHMZ text is "the case of X1(21)". It states that J1(21)(Q) is cyclic of order 364 and that the rational cusps generate only the subgroup of order 364/2. |
| OPT-3 | main tex 83 | FIXED | "All torsion theorems proved here are obtained by one method." |

The D-1 attributions, checked against the [Yang2] text copy:
- **E_{g+N} = E_{−g} = −E_g** is attributed to [Yang, Cor. 2] ([Yang2, Prop. 1]). Prop. 1 is headed "[30, Corollary 2]".
- **(14.4)** is attributed to [Yang, Cor. 3] ([Yang2, Prop. 2]). Prop. 2 is headed "[30, Corollary 3]" and includes the reduction for odd N to Σ e_g ≡ 0 mod 12 and Σ g² e_g ≡ 0 mod N.
- **(14.5)** is attributed to [Yang, Lemma 2] ([Yang2, Prop. 3]). Prop. 3 is headed "[30, Lemma 2]" and gives the order (c,N)·B₂(ag/(c,N))/2 at the cusp a/c.
- Reference [30] in Yang2 is the paper's [Yang] (Bull. London Math. Soc. 36 (2004), 671–682).

## Hunks
- **J_1 files and main tex.** These 5 hunks are exactly D-1, OPT-1, OPT-2 and OPT-3: two in sec_j1pp, one in sec_j1, the second sec_intro hunk and one in the main tex. No other wording changed.
- **The other 6 hunks** carry the J_0 items O1–O5 from the other audit: the first sec_intro hunk, sec_l2a, sec_l2b (two hunks), sec_l2d and sec_roots.
  - Each is an explanatory sentence inside a proof or a remark, and none touches J_1.
  - The new intro sentence about Yoo's theorem in the proof of Theorem C(ii) agrees with intro line 82 and Remark 15.2(1).
- **Statements.** My extended statement screen (`stmt_screen_all.py`) confirms the author's count: all 116 theorem-like environments are byte-identical to v2 in a raw comparison. These are Theorems A–C and every theorem, lemma, corollary, proposition and definition. Of the 20 remark environments, only Remarks 14.10 changed, and only by the OPT-2 citation.
- **PDF.** The v2.1 PDF text contains the new passages, with citations and statement numbers resolved.
- **Checkers.** My deltaB checkers still pass after re-running. `deltaB_check.py` gives the same output as before (286 checks, 68 negative controls) and `deltaB_tables.py` passes.

The delta-B checks used:
- `fresh_diff_v2_v21.patch`
- `stmt_screen_all.py` (cd666005…) and its output `stmt_screen_all.out` (72831162…)
- `pdf_v21.txt`
- `deltaB_check.rerun.txt`

## Overall verdict: ACCEPT
