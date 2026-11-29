# Verification

The main theorems are proved in the final manuscript under `paper/`. The plain-text proof sources used for the mathematical core are included as scrubbed public copies under `verification/core/proofs/`; source hashes, copy hashes and substitutions are listed in `verification/README.md`.

## Running the checks

The single entry point is:

```text
python3 -I verification/run.py
```

The optimized-mode command must produce the same bytes:

```text
python3 -I -O verification/run.py
```

The runner uses only the Python standard library, runs every included standard-library checker, checks each recorded output against a hard-coded SHA-256 value, and exits nonzero on any checker, output, or return-code mismatch. It prints one `PASS` line per checker and a final `RESULT: PASS` line.

## What is checked

- The `J_0(N)` 3-primary checks cover the finite facts used for the two 3-primary proof branches and exact Eisenstein-kernel comparisons.
- The `J_0(N)` 2-primary checks cover odd prime powers, odd levels, levels twice an odd integer, and levels divisible by four.
- The `J_1(p)` checks cover the prime-level cuspidal lattice, finite group calculations, Hecke relations, prime-power pattern calculations, and the exact indices at `N = 25`, `49`, and `121`.
- The Appendix A checker independently recomputes the cusp-orbit data, divisor matrix, lattice ranks, determinants, invariant factors, class-number controls, and eta-unit checks used in the computation behind Proposition 14.9.
- The paper-level checks cover the revised text, cusp orbits, eta-unit identities, the order-two point at `X_1(49)`, negative controls, and the two delta audits.

## External screening

Files under `verification/screening/` are recorded screening or external-tool artifacts. They are not run by `verification/run.py`: the GP and shell files require PARI/GP, and the numerical scripts use floating-point arithmetic. They are listed here as “screening / external tool” rather than as proof checkers.

At `N = 65` the paper compares its corollary on elliptic points of order 2 with the Mordell–Weil group determined by Box, Gajović and Goodman (IMRN 2023, Theorem 4.2 and §5.2.4). The comparison rests on a floating-point identification (`verification/screening/j0_odd/`) and is not part of any proof.

## Scope

The exact computations are finite consistency checks; the proofs of Theorems A, B, B′ and C do not depend on these checks; the proof of Proposition 14.9 (the indices at `N = 49` and `121`) is the exact computation of Appendix A, which the Appendix A and index checkers repeat. No Lean verification is included.

`paper_j1/deltaB_mutation.py` creates and removes nine temporary files `deltaB_mutant_NN.py` in a temporary directory outside the repository.
