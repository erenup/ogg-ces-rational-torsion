import OggCES.GammaOneCuspGaloisOrbits

/-! # Theorems B′ and C(iv) for all prime-power levels -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.Yang OggCES.J1.HeckeRelation

/-- The good-prime boundary formula on the actual odd-level curve for every
Galois-invariant degree-zero cuspidal divisor. -/
theorem theta_invariant_cusp_odd {N r : ℕ} [NeZero N] [Fact r.Prime] (odd : Odd N) (good : r.Coprime N)
    (D : invariantPoleDivisors N) : theta good D.val.val = 0 := by
  obtain ⟨C,inj⟩ := odd_level_cusp_coordinates odd
  exact theta_boundary_of_yang_coordinates good odd C inj D

/-- At every odd level, invariant degree-zero cuspidal divisors represent torsion classes. -/
theorem invariant_cuspidal_torsion_odd {N : ℕ} [NeZero N] (odd : Odd N) (D : invariantPoleDivisors N) :
    IsOfFinAddOrder (Pic0.mk D.val) := by
  obtain ⟨C,inj⟩ := odd_level_cusp_coordinates odd
  exact cuspidal_torsion_of_yang_coordinates odd C inj D

variable {p ℓ a : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

/-- Theorem C(iv). At every level p^a, p ≥ 5 and a ≥ 1, an open divisor
divisible by ℓ ≠ p gives a rational modular unit times a rational ℓ-th power. -/
theorem prime_power_affine_factorization_away (large : 5 ≤ p) (pos : 1 ≤ a) (different : ℓ ≠ p) :
    AffineUnitFactorization (p^a) ℓ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  exact prime_power_factorization_of_cusp_coordinates large different k fun j _ ↦
    odd_level_cusp_coordinates (((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow (n := j+2))

/-- Theorem B′. At every level p^a, p ≥ 5 and a ≥ 1, the rational ℓ-primary
torsion, rational cuspidal divisor classes and rational geometric cuspidal classes
have equal ℓ-primary parts for ℓ ≠ p. The rational cuspidal subgroup is ℓ-saturated. -/
theorem prime_power_primary_cuspidal_and_saturation (large : 5 ≤ p) (pos : 1 ≤ a) (different : ℓ ≠ p) :
    let N := p^a
    let P := AddCommGroup.primaryComponent (rationalJOne N) ℓ
    (AddCommGroup.torsion (rationalJOne N) ⊓ P = rationalCuspidalClasses N ⊓ P) ∧
    (rationalCuspidalClasses N ⊓ P = geometricCuspidalClasses N ⊓ P) ∧
    ∀ x : rationalJOne N, ℓ • x ∈ rationalCuspidalClasses N → x ∈ rationalCuspidalClasses N := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  exact prime_power_primary_of_cusp_coordinates large different k fun j _ ↦
    odd_level_cusp_coordinates (((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow (n := j+2))

end OggCES.J1.Cuspidal

