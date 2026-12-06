import OggCES.GammaOneHeckeStepAtBoundary
import OggCES.GammaOnePrimeOddFactorization

/-! # Theorems B, B′ and C(iv) at a prime level away from the level prime -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.HeckeRelation OggCES.J1.GoodReduction.DyadicModel
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

/-- The Hecke identity at residue characteristic two on X₁(p), including
the case of a nonzero half-divisor class in the reduction kernel. -/
theorem prime_dyadic_hecke_step (large : 5 ≤ p) (good : Nat.Coprime 2 p)
    (f : (x1FunctionField p)ˣ) (ord : OpenDivisible p 2 f) :
    ∀ n>0, Fourier.pattern p 2 (.ofMul f) (n*2) =
      Fourier.pattern p 2 (.ofMul (translate p (ZMod.unitOfCoprime 2 good) f)) n := by
  exact dyadic_step_of_invariant_boundary good
    (fun U ↦ theta_prime_invariant_cusp p large good U.val.val U.property.1 U.property.2) f ord

/-- At prime level p every rational function with ℓ-divisible divisor off
the cusps is a modular unit times a rational ℓ-th power when ℓ differs from p. -/
theorem prime_affine_factorization_away (large : 5 ≤ p) (different : ℓ ≠ p) : AffineUnitFactorization p ℓ := by
  by_cases two : ℓ=2
  · subst ℓ
    apply prime_factorization_of_residue_patterns large different
    intro f ord
    have rel (r : ℕ) (pr : r.Prime) (good : r.Coprime p) (g : (x1FunctionField p)ˣ) (hg : OpenDivisible p 2 g) :
        ∀ n>0, Fourier.pattern p 2 (.ofMul g) (n*r) =
          Fourier.pattern p 2 (.ofMul (translate p (ZMod.unitOfCoprime r good) g)) n := by
      let : Fact r.Prime := ⟨pr⟩
      by_cases eqn : r=2
      · subst r; exact prime_dyadic_hecke_step large good g hg
      · exact prime_hecke_step large good eqn g hg
    obtain ⟨c,values⟩ := signed_residue_pattern ((Fact.out : p.Prime).odd_of_ne_two (by omega)) (by omega)
      rel f ord
    exact ⟨c,fun n pos away ↦ values n pos ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr away).symm⟩
  · exact prime_affine_factorization_odd large (by have := (Fact.out : ℓ.Prime).two_le; omega) different

/-- For every prime ℓ distinct from p, including two, the rational ℓ-primary
torsion of the prime-level Jacobian equals the ℓ-primary rational cusp differences. -/
theorem prime_primary_rational_cusp_differences_away (large : 5 ≤ p) (different : ℓ ≠ p) :
    let P := AddCommGroup.primaryComponent (rationalJOne p) ℓ
    AddCommGroup.torsion (rationalJOne p) ⊓ P = rationalCuspDifferences p ⊓ P := by
  have eqn := theoremBPrime_of_affine_factorization p (Fact.out : ℓ.Prime).pos
    (prime_affine_factorization_away large different)
  simpa only [rationalCuspidalClasses_eq_differences_prime (p := p) large] using eqn

/-- The three ℓ-primary subgroups in B′ coincide, and the rational cuspidal
subgroup is ℓ-saturated, at every prime level p ≥ 5 with ℓ different from p. -/
theorem prime_primary_cuspidal_and_saturation (large : 5 ≤ p) (different : ℓ ≠ p) :
    let P := AddCommGroup.primaryComponent (rationalJOne p) ℓ
    (AddCommGroup.torsion (rationalJOne p) ⊓ P = rationalCuspidalClasses p ⊓ P) ∧
    (rationalCuspidalClasses p ⊓ P = geometricCuspidalClasses p ⊓ P) ∧
    ∀ x : rationalJOne p, ℓ • x ∈ rationalCuspidalClasses p → x ∈ rationalCuspidalClasses p := by
  have sat := cuspidal_saturated_of_affine_factorization p (Fact.out : ℓ.Prime).pos
    (prime_affine_factorization_away large different)
  exact ⟨theoremBPrime_of_affine_factorization p (Fact.out : ℓ.Prime).pos (prime_affine_factorization_away large different),
    (inf_eq_right.mpr sat.primary_le).trans
      (inf_eq_right.mpr (sat.primary_le.trans (rational_le_geometric p))).symm,sat⟩

end OggCES.J1.Cuspidal

