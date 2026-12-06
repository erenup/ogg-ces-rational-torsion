# Lean formalization

This folder contains a formalization in Lean 4, by the team of Jingjing Wei, of two things:
- the unbounded denominators theorem of Calegari, Dimitrov and Tang;
- the main theorems of version 1.0 of this paper.

Lean checks every proof using only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The folder is licensed under the Apache License 2.0; see the `LICENSE` and `NOTICE` files in each subfolder.

## `unbounded-denominators/`

This subfolder contains the unbounded denominators theorem [CDT, Theorem 1.0.1], in its integer form and in its form over a number field.
- It uses Lean v4.37.0-rc1 and depends only on Mathlib.
- Run `lake exe cache get`, `lake build` and `lake env lean Audit.lean`.
- Its README states the theorem and lists the expected output.

## `ogg-ces/`

This subfolder contains the main theorems of version 1.0, together with their own copy of the unbounded denominators theorem.
- It uses Lean v4.33.1. It depends on a public Lean formalization of Fermat's Last Theorem, pinned in `lakefile.toml`.
- Run `MATHLIB_NO_CACHE_ON_UPDATE=1 lake build +OggCES.PaperVerification`. This checks the axioms of 33 declarations, among them the four main theorems and both forms of the unbounded denominators theorem.
- No Mathlib cache exists for this pin, so Mathlib is built from source.

The main theorems are listed below with their Lean names and the corresponding results of version 3.0.
- **Theorem A**, for J₀(N) at every level N ≥ 1:
  - Lean: `OggCES.J0.UpstreamModular.theoremA_all_levels`;
  - version 3.0: Corollary 24.1.
- **Theorem B**, for J₁(p) with p ≥ 5:
  - Lean: `OggCES.J1.Cuspidal.theoremB_all_prime_levels` and `OggCES.J1.Cuspidal.prime_all_cuspidal_groups`;
  - version 3.0: Theorem 20.1 at N = p, and Corollary 20.3.
- **Theorem B′**, for J₁(pᵃ) with p ≥ 5, at primes ℓ ≠ p:
  - Lean: `OggCES.J1.Cuspidal.prime_power_primary_cuspidal_and_saturation`;
  - version 3.0: Theorem 20.1 at N = pᵃ, for ℓ ≠ p.
- **Theorem C(i)–(iii)**:
  - Lean: `OggCES.J0.UpstreamModular.gammaZero_open_factorization_all_primes` and `OggCES.J0.UpstreamModular.gammaZero_rational_function_factorization`;
  - version 3.0: Corollary 24.2.
- **Theorem C(iv)**:
  - Lean: `OggCES.J1.Cuspidal.prime_power_affine_factorization_away`;
  - version 3.0: Theorems 15.1 and 17.1 at N = pᵃ.

The remaining results of version 3.0 are being formalized.

## Reference

[CDT] F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc. 38 (2025), 627–702; arXiv:2109.09040.
