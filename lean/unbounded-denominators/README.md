# The unbounded denominators theorem in Lean 4

This folder contains a complete formalization in Lean 4 of the unbounded denominators theorem of Calegari, Dimitrov and Tang [CDT, Theorem 1.0.1]. It covers both the integer form and the form over a number field.

Formalization: Jingjing Wei's team.

## Main results

The two theorems are in `OggCES/CDTIntegerTheorem.lean`. Neither takes any hypothesis:

```lean
theorem integerCDT : OggCES.J0.TraceCongruence.IntegerCDT
theorem numberFieldCDT {K : Type*} [Field K] [NumberField K] (ι : K →ₐ[ℚ] ℂ) :
    OggCES.J0.CongruenceFourier.NumberFieldCDT ι
```

The integer statement is defined in `OggCES/TraceCongruence.lean`:

```lean
def IntegerCDT : Prop :=
  ∀ (Γ : Subgroup SL(2,ℤ)), Γ.FiniteIndex → ∀ (k : ℤ) (w : SL(2,ℤ) → ℕ),
    (∀ g, 0 < w g) → ∀ (f : ℍ → ℂ), f ∈ weakForms Γ k w → ∀ (h : ℕ), 0 < h →
    ∀ a : ℕ → ℤ, Expansion h (fun n ↦ (a n : ℂ)) f → f ∈ congruence k
```

In words, take:
- a finite-index subgroup Γ of SL₂(ℤ) and an integer k;
- a function f that is holomorphic on the upper half-plane and invariant under Γ in weight k;
- the condition that f is meromorphic at every cusp. This is `weakForms`: for each g, the translate f|ₖg is a meromorphic function of exp(2πiz/w(g)).

Suppose f(z) = Σₙ a(n)·exp(2πiz/h)ⁿ with every a(n) an integer; this is `Expansion`. Then, for some m ≥ 1, f is invariant in weight k under the principal congruence subgroup Γ(m); this is `congruence k`.

Taking h = 2N gives the normalization of [CDT]: q = e^{πiτ} and f ∈ ℤ[[q^{1/N}]].

The number-field statement `NumberFieldCDT ι` is defined in `OggCES/CongruenceFourierField.lean`. It is the same statement with coefficients ι(a(n)), where a(n) lies in the ring of integers of a number field K and ι : K → ℂ is an embedding. This is the form of [CDT, Remark 6.3.1] for a given K.

## Checking the proof

The toolchain is Lean v4.37.0-rc1. Mathlib is pinned in `lake-manifest.json` at commit 5d3d31c50c7b58ed18150f0b58034c12cf3c6afa. With elan installed, run:

```
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` does three things:
- it restates both theorems by their types;
- it prints the axioms each one uses;
- it checks that every declaration in the folder uses only `propext`, `Classical.choice` and `Quot.sound`.

Its output is:

```
'OggCES.CDT.WeakFields.integerCDT' depends on axioms: [propext, Classical.choice, Quot.sound]
'OggCES.CDT.WeakFields.numberFieldCDT' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 12960 declarations, including 10353 theorems. Axioms: [propext, Classical.choice, Quot.sound]
```

A fresh build (`lake build`, 11,070 jobs including the Mathlib cache) finishes with no errors and no `sorry`.

## Contents

The folder has 442 Lean files and 95,053 lines. Its only dependency is Mathlib.

- `OggCES/`: 387 files containing the proof. They are unchanged from the formalization of [NNWZZ], a paper that uses the theorem; the module prefix `OggCES` comes from that project. The main stages are:
  - holonomy bounds: `CDTTensorRank.lean`, `CDTBoundaryMultiplier.lean`, `CDTHolonomyFieldDegree.lean`;
  - Siegel's lemma, taken from Mathlib: `CDTAuxiliarySeries.lean`, `CDTAuxiliaryInequality.lean`;
  - growth on punctured discs: `CDTPuncturedMean.lean`;
  - growth through Ihara's theorem: `CDTArithmeticCSP.lean`, `CDTIharaJointCSP.lean`, `CDTBoundedOrbitDoubling.lean`;
  - primes in one residue class: `CDTProgressionGrowth.lean`, `CDTSparsePrimeGrowth.lean`;
  - the final assembly: `CDTOrbitGrowth.lean`, `CDTWeakOrbitDegree.lean`;
  - the number-field form: `EmbeddingTraceCDT.lean`, `AllWeightsConjugate.lean`.
- `OggCES/Vendor/Ihara/`: 55 files proving Ihara's theorem, the congruence subgroup property of SL₂(ℤ[1/p]). They are ported from a public Lean formalization of Fermat's Last Theorem and are distributed under the Apache License 2.0; see `LICENSE`, `NOTICE`, `ATTRIBUTION.md` and `PORT.md` in that folder; `PORT.md` describes the changes made in the port.
- Six files were added for this folder: `lakefile.toml`, `UnboundedDenominators.lean`, `Audit.lean`, `LICENSE`, `NOTICE` and this README.

## License

The folder is licensed under the Apache License 2.0; see `LICENSE` and `NOTICE`. Mathlib and the vendored Ihara files are under the same license. The upstream notices of the Ihara files are kept in `OggCES/Vendor/Ihara/`.

## References

- [CDT] F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc. 38 (2025), 627–702; arXiv:2109.09040.
- [NNWZZ] F. Najman, P. Nie, J. Wei, W. Zhu, K. Zou, *Rational torsion of modular Jacobians*, https://github.com/erenup/ogg-ces-rational-torsion.
