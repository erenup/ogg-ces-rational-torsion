import OggCES.UpstreamCuspidalClasses
import OggCES.LargePrimeHeckeCriterion
import OggCES.CompactLevelOneGeometry

/-!
# The large-prime theorem on the arithmetic divisor-class Jacobian

This transfers the Hecke criterion to the arithmetic fixed subgroup of
the FLT Jacobian. Both cuspidal subgroups are specified by divisor support
at the poles of j in its function fields.
-/

section
noncomputable section

namespace OggCES.J0.UpstreamModular
open CompactChart CompactWeil

/-- The geometric modular Jacobian at level one is trivial. -/
theorem subsingleton_jZero_one : Subsingleton (ModularCurve.JZero 1) := by
  have := CompactLevelOne.degree_zero_trivial (AlgebraicClosure ℚ)
  exact (jacobianEquiv 1).injective.subsingleton

/-- At level one the torsion, geometric cuspidal and rational cuspidal subgroups coincide
integrally. -/
theorem torsion_eq_cuspidal_one :
    AddCommGroup.torsion (rationalJZero 1) = geometricCuspidalPoints 1 ∧
      geometricCuspidalPoints 1 = rationalCuspidalPoints 1 := by
  have := subsingleton_jZero_one
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private theorem primary_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (ℓ : ℕ) (x : A) :
    x ∈ AddCommGroup.primaryComponent A ℓ ↔ e x ∈ AddCommGroup.primaryComponent B ℓ := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← map_nsmul e, hk, map_zero]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, e.injective (by rw [map_nsmul, hk, map_zero])⟩

/-- For every positive level and prime at least five, scalar Hecke action
at the good primes implies both rational cuspidal equalities on JZero. -/
theorem three_primary_of_hecke {ℓ : ℕ} [Fact ℓ.Prime] (large : 5 ≤ ℓ)
    (hecke : RationalLevel.PrimaryHeckeAction ℓ) (N : ℕ) [NeZero N] :
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J ℓ
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P := by
  dsimp only
  let e := rationalJacobianEquiv N
  obtain ⟨h₁, h₂⟩ := RationalLevel.three_primary_of_primary_hecke large hecke N
    (Nat.pos_of_ne_zero (NeZero.ne N))
  have tors {A : Type} [AddCommGroup A] (x : A) (hx : x ∈ AddCommGroup.primaryComponent A ℓ) :
      x ∈ AddCommGroup.torsion A := by
    obtain ⟨k, hk⟩ := hx
    exact (AddCommGroup.mem_torsion x).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ℓ ^ k, pow_pos (Fact.out : ℓ.Prime).pos k, hk⟩)
  constructor
  · ext x
    constructor
    · rintro ⟨_, hx⟩
      have h := (primary_equiv e ℓ x).mp hx
      exact ⟨(mem_geometricCuspidalPoints N x).mpr
        (((SetLike.ext_iff.mp h₁ (e x)).mp ⟨tors _ h, h⟩).1), hx⟩
    · rintro ⟨_, hx⟩
      exact ⟨tors _ hx, hx⟩
  · ext x
    constructor
    · rintro ⟨hc, hx⟩
      have h := (SetLike.ext_iff.mp h₂ (e x)).mp
        ⟨(mem_geometricCuspidalPoints N x).mp hc, (primary_equiv e ℓ x).mp hx⟩
      exact ⟨(mem_rationalCuspidalPoints N x).mpr h.1, hx⟩
    · rintro ⟨hc, hx⟩
      have h := (SetLike.ext_iff.mp h₂ (e x)).mpr
        ⟨(mem_rationalCuspidalPoints N x).mp hc, (primary_equiv e ℓ x).mp hx⟩
      exact ⟨(mem_geometricCuspidalPoints N x).mpr h.1, hx⟩

end OggCES.J0.UpstreamModular
