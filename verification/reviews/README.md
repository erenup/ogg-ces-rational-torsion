# Review index

The full reports numbered 01–26 are kept in the authors' records; `SOURCE_REVIEWS.md` gives the public file, version, bound hash, verdict and correction destinations for each. The retained reports below are public copies of the paper reviews, in review order. Inside the reports, files carry their public names, but the hashes are those of the versions the reviewer received.

| No. | Public report | What it reviewed; verdict; bound hash |
| ---: | --- | --- |
| 27 | `27-paper-main-j0.md` | `torsion_modular_jacobians.tex`, source package — NEEDS FIX (minor revision) — `8d3adfef735262cb67682bd6dc6655a04f2759ee62dbfffcba173769822d4f59` |
| 28 | `28-paper-main-j1.md` | `torsion_modular_jacobians.tex`, source package — FAITHFUL, ACCEPT WITH MINOR CORRECTIONS — `8d3adfef735262cb67682bd6dc6655a04f2759ee62dbfffcba173769822d4f59` |
| 29 | `29-paper-f1.md` | `torsion_modular_jacobians.tex` and `sec_j1pp.tex`, source package — ACCEPT WITH MINOR FIXES — `8d3adfef735262cb67682bd6dc6655a04f2759ee62dbfffcba173769822d4f59`; `515469fadde9a4fb19c7990573850cac5aa3ad13f152ca5d791db59276e01f73` |
| 30 | `30-paper-delta-j0.md` | v1 → v2 J₀ paper revision — ACCEPT — `b0e7f8eaa97b83c263ca720efe1fcb7dd3cf84819737e8d20cb834e57961e053` |
| 31 | `31-paper-delta-j1.md` | v1 → v2 J₁ paper revision — ACCEPT WITH MINOR FIXES — `b0e7f8eaa97b83c263ca720efe1fcb7dd3cf84819737e8d20cb834e57961e053` |
| 32 | `32-paper-delta-j0-v21.md` | v2 → v2.1 J₀ paper revision — ACCEPT — `c7c4d283eb0eb269776ae2d0e4e61c89c72855db4231b464858c686f446242a5` |
| 33 | `33-paper-delta-j1-v21.md` | v2 → v2.1 J₁ paper revision — ACCEPT — `c7c4d283eb0eb269776ae2d0e4e61c89c72855db4231b464858c686f446242a5` |
| 34 | `34-paper-delta-j1-v22.md` | v2 → v2.2 J₁ paper revision and Appendix A — ACCEPT — `de3bdb601a66782a378dae086b5dfaa979258d895f1ed696c2f3f14821f5019d`; `a9268cc86961abecbef0e0b795e621e61047064eb87e7f7f17d70611c877ddcc` |

The reports numbered 01–26 are represented by `SOURCE_REVIEWS.md` rather than full public copies.

Substitution legend for this folder: source-local proof labels become `[SELF_CONTAINED_SOURCE]`, `[THREE_PRIMARY_SOURCE]` and `[TWO_PRIMARY_SOURCE]`; checker references use their public paths; source-version labels use the public proof filename and version; local paths and process-only wording are omitted. Mathematical sentences, findings, headings and verdicts are retained; the copies apply only public-name, path and report-reference substitutions.

Public report-label legend:

| Label used in a retained report | Public report number(s) |
| --- | --- |
| the self-contained p-part review, `[reports 03–04]` rev1/rev2 | 03 / 04 |
| the precursor self-contained p-part review, `[reports 01–02]` rev1/rev2 | 01 / 02 |
| the three-primary review, `[reports 05–06]` rev1/rev2 | 05 / 06 |
| the reviews of `THREE_BRANCH_C.md` version 1, `[reports 08–09]` rev1/rev2 | 08 / 09 |
| the 3-primary-d review, `[reports 10–11]` rev1/rev2 | 10 / 11 |
| the p2G review, `[reports 12–13]` rev1/rev2 | 12 / 13 |
| the delta review of `MAIN_PROOF.md` and `SELF_CONTAINED_PROOF.md` version 2, `[report 07]` | 07 |
| the v2 delta review, `[report 14]` | 14 |
| the odd-level review, `[reports 15–16]` rev1/rev2 | 15 / 16 |
| the odd-level v2 review, `[reports 17–18]` | 17 / 18 |
| the twice-odd review, `[reports 19–20]` rev1/rev2 | 19 / 20 |
| the four-divisible review, `[reports 21–22]` rev1/rev2 | 21 / 22 |
| the reviews of `J1_MAIN_PROOF.md` version 1, `[reports 23–24]` rev1/rev2 | 23 / 24 |
| the J₁ prime-power review, `[reports 25–26]` rev1/rev2 | 25 / 26 |

## Markdown math checker

The repository Markdown profile is checked with `python3 -I -B tools/check_markdown_math.py` from the repository root. `paper/README.md`, this index and every non-review Markdown file pass. Review copy 29 uses only delimiter changes to GitHub's protected `$`backtick`$` form; its quoted source math is retained. The four command-macro findings that remain inside that protected source quote are exempt for the same fidelity reason. Review copy `30-paper-delta-j0.md` is exempt because line 58 retains an escaped table pipe quoted from the original report; the checker flags it as norm-bar syntax. Review copy `34-paper-delta-j1-v22.md` is exempt for its two verbatim code-literal lines quoting the appendix declaration and the input line of the appendix. The documented exemptions are limited to review copies 29, 30 and 34; they do not apply to `paper/README.md` or any proof, checker or documentation Markdown.
