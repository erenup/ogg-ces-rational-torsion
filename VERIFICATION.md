# Verification

The main theorems are proved in the final manuscript under `paper/`. The exact checks of the merged paper are in `verification/j1n/`. The plain-text proof sources used for the mathematical core of the earlier version (tag v1.0) are included as scrubbed public copies under `verification/core/proofs/`; source hashes, copy hashes and substitutions are listed in `verification/README.md`.

## Running the checks

The entry point for the checks under `verification/core/` is:

```text
python3 -I verification/run.py
```

The optimized-mode command must produce the same bytes:

```text
python3 -I -O verification/run.py
```

The runner uses only the Python standard library, runs every included standard-library checker under `verification/core/checkers/`, checks each recorded output against a hard-coded SHA-256 value, and exits nonzero on any checker, output, or return-code mismatch. It prints one `PASS` line per checker and a final `RESULT: PASS` line.

The checks of the merged paper are run separately; their commands and recorded outputs are listed in the section “Checks of the merged paper” below.

## What is checked

The checks run by `verification/run.py` were written for the earlier version (tag v1.0); theorem, proposition, section and line numbers inside them, in the proof copies and in the review copies refer to that version.

- The `J_0(N)` 3-primary checks cover the finite facts used for the two 3-primary proof branches and exact Eisenstein-kernel comparisons.
- The `J_0(N)` 2-primary checks cover odd prime powers, odd levels, levels twice an odd integer, and levels divisible by four.
- The `J_1(p)` checks cover the prime-level cuspidal lattice, finite group calculations, Hecke relations, prime-power pattern calculations, and the exact indices at `N = 25`, `49`, and `121`.
- The Appendix A checker independently recomputes the cusp-orbit data, divisor matrix, lattice ranks, determinants, invariant factors, class-number controls, and eta-unit checks used in the computation behind Proposition 14.9 of the earlier version.
- The paper-level checks cover the revised text, cusp orbits, eta-unit identities, the order-two point at `X_1(49)`, negative controls, and the two delta audits.

## Checks of the merged paper

The folder `verification/j1n/` contains the data file and the checkers named in Appendix A.2 of the paper and the directory `level195/` named in Section 26. All scripts use only the Python standard library and fail closed: a failed check raises an exception or returns a nonzero exit status.

- `check_cuspidal_table.py` reads `cuspidal_N200.tsv`. For every level `1 ≤ N ≤ 200` it recomputes, from the integer presentation of Appendix A.2, the order and all nontrivial invariant factors of the group of classes of Galois-stable cuspidal divisors of degree zero on `X_1(N)`, the number of geometric cusps and the number of Galois orbits, and requires equality with the corresponding row of the table. Each order is also compared with an independent Bernoulli determinant. With `--controls` it requires the rejection of four deliberate errors: a nonintegral cusp order, a wrong doubled eta singleton, an order that differs from the independent determinant, and a cyclic group of the same order substituted for the group at level 16. With `--emit` it writes the recomputed table to standard output.
- `check_index_matrices.py` regenerates the divisor matrices from the Bernoulli order formula, extracts the projected matrices, and checks the five tests listed in Appendix A.1 at `N = 25`, `49` and `121`; these are the integer presentations used in Proposition 25.5.
- `level195/geometric.py` is the exact certificate for the geometric part of Proposition 26.1 at level 195: it computes the windings of the Siegel orbit products on the free cycles (2016 cosets, 48 cusps, 337 free cycles, cusp rank 47, 140 dyadic divisions in the saturation step) and checks that the saturated membership tests reject the kernel character of `H′` and accept the control character of `H₁`.
- `level195/characters.py` checks the characters of the explicit units of Section 26 on the two covers and enumerates the geometrically étale double steps between intermediate curves at all levels `1 ≤ N ≤ 195`: there are 804; all 756 below 195 have stably cuspidal kernel, and four of the 48 at 195 fail that condition.
- `level195/replay.py` reruns both certificates under `python3 -I` and `python3 -I -O`, requires byte equality with `geometric.out` and `characters.out`, and requires the rejection of seven deliberate mutations (five of the geometric certificate and two of the character certificate) with the specified error.

Run each command from the repository root under `python3 -I` and under `python3 -I -O`:

| Command | Recorded output | Output sha256 |
| --- | --- | --- |
| `python3 -I verification/j1n/check_cuspidal_table.py` | `verification/j1n/check_cuspidal_table.out` | `d684eaab7ccd649f6c9960683c914de8d9fc4a87b41720e52ae560a9bd76aa9b` |
| `python3 -I verification/j1n/check_cuspidal_table.py --controls` | `verification/j1n/check_cuspidal_table_controls.out` | `08ed434edb0366b3285b40b5a886cae20add9c7ef586e7f39bb3a3b387e04801` |
| `python3 -I verification/j1n/check_index_matrices.py` | `verification/j1n/check_index_matrices.out` | `e9243c293e6bb5c5f16874a5a0cc6f7921d038327e47f32bc95ab532d45c21a4` |
| `python3 -I verification/j1n/level195/geometric.py` | `verification/j1n/level195/geometric.out` | `de91c5f0749be701f35fa8fe673a5942d3cf67edd53a8b675de137eadcd101e5` |
| `python3 -I verification/j1n/level195/characters.py` | `verification/j1n/level195/characters.out` | `809445e47213b938fe3cfc7584039e071f23d2c370d972b21f160485c0f9c838` |
| `python3 -I verification/j1n/level195/replay.py` | `verification/j1n/level195/replay.out` | `a0a162f154e9a2aeaa637a894506536f1f9f7280dac2797b270e8e4c1bd342c0` |

In both modes every command exits with status 0, writes nothing to standard error, and prints exactly the bytes of its recorded output. For example:

```text
out=$(mktemp) && python3 -I -O verification/j1n/check_index_matrices.py > "$out" && cmp "$out" verification/j1n/check_index_matrices.out
```

The recorded outputs are:

```text
check_cuspidal_table.out:
PASS levels 1..200: all invariant factors, orders, cusp counts and orbit counts

check_cuspidal_table_controls.out:
REJECT turn: nonintegral cusp order
REJECT eta: wrong doubled eta singleton
REJECT relation: order differs from independent Bernoulli determinant
REJECT same-order substitution at level 16

check_index_matrices.out:
PASS N=25: M_N=(227555,), H_N=('1',), R_N=(227555,)
PASS N=49: M_N=(7, 52367710906884085342), H_N=(2,), R_N=(7, 26183855453442042671)
PASS N=121: M_N=(11, 121, 605, 806212523746336338419083589363490999138663847645385747758568203741591103115923975), H_N=(25,), R_N=(11, 121, 121, 161242504749267267683816717872698199827732769529077149551713640748318220623184795)
PASS A.1 checks at N=25,49,121

level195/geometric.out:
cosets=2016 cusps=48 free_cycles=337 orbit_products=98 cusp_rank=47 dyadic_divisions=140
saturated membership: kernel <-1,187> = False; kernel <-1,187^2,181> = True; kernel <-1,47> = False
separating cycle indices (zero based): 0 6 8 10 11 12 13 17 18 20 22 23 24 25 26 30 31 32 33 35 36 37 38 41 43 44 45 46 48 49 51
PASS doubled period columns give the same saturated space; empty span rejects known cusp character

level195/characters.out:
base unit characters on (187,181), as bits: [(0, 0), (1, 0)]
second cover: restriction and full kernel signs verified, including w=-1 on both units
levels 1..194: 756 etale double steps, no failures
levels 1..195: 804 etale double steps; 4 failures, all at 195

level195/replay.out:
PASS geometric exact output in both modes and 5 negative controls
PASS characters exact output in both modes and 2 negative controls
```

## External screening

Files under `verification/screening/` are recorded screening or external-tool artifacts. They are not run by `verification/run.py`: the GP and shell files require PARI/GP, and the numerical scripts use floating-point arithmetic. They are listed here as “screening / external tool” rather than as proof checkers.

At `N = 65` the paper compares its corollary on elliptic points of order 2 with the Mordell–Weil group determined by Box, Gajović and Goodman (IMRN 2023, Theorem 4.2 and §5.2.4). The comparison rests on a floating-point identification (`verification/screening/j0_odd/`) and is not part of any proof.

## Scope

For the earlier version, the exact computations under `verification/core/` are finite consistency checks; the proofs of its Theorems A, B, B′ and C do not depend on these checks; the proof of its Proposition 14.9 (the indices at `N = 49` and `121`) is the exact computation of its Appendix A, which the Appendix A and index checkers repeat. In the merged paper, Proposition 25.5 rests on the integer presentations of Appendix A.1, repeated by `verification/j1n/check_index_matrices.py`, and the finite computation of Proposition 26.1 is repeated by the scripts in `verification/j1n/level195/`. No Lean verification is included.

`paper_j1/deltaB_mutation.py` creates and removes nine temporary files `deltaB_mutant_NN.py` in a temporary directory outside the repository.
