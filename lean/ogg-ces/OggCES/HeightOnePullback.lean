/-
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.NumberTheory.RamificationInertia.Valuation

/-!
# Pullback of orders on affine Dedekind curves

A commuting square of rings and fraction fields determines the change of order
at heights one. Both degeneracy maps on the normalized affine modular curves
give squares of this form.
-/

noncomputable section

namespace OggCES.J0.HeightOnePullback

open IsDedekindDomain WithZero

/-- The order of the pullback of a rational function at a prime above `v`
is the ramification index times its order at `v`. -/
theorem neg_log_map {A B K L : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    (i : A →+* B) (j : K →+* L)
    (comm : j.comp (algebraMap A K) = (algebraMap B L).comp i)
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
    (over : v.asIdeal = w.asIdeal.comap i) (x : K) :
    letI := i.toAlgebra;
    -log (w.valuation L (j x)) =
      (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * -log (v.valuation K x) := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := (j.comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' comm
  let : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr <| by
    intro a b eqn
    apply IsFractionRing.injective A K
    apply j.injective
    exact (RingHom.congr_fun comm a).trans
      ((congrArg (algebraMap B L) eqn).trans (RingHom.congr_fun comm b).symm)
  let : w.asIdeal.LiesOver v.asIdeal := ⟨over⟩
  change -log (w.valuation L (algebraMap K L x)) = _
  rw [← HeightOneSpectrum.valuation_liesOver L v w, log_pow, nsmul_eq_mul, mul_neg]

/-- Pull back a finite integral divisor along a map with finite fibers,
multiplying each coefficient by the weight at the point above it. -/
def weightedPullback {A B : Type*} (f : B → A) (weight : B → ℤ)
    (finite : ∀ a, (f ⁻¹' {a}).Finite) : (A →₀ ℤ) →+ (B →₀ ℤ) where
  toFun D := Finsupp.ofSupportFinite (fun w ↦ weight w * D (f w)) (by
    apply (D.support.finite_toSet.preimage' (fun a _ ↦ finite a)).subset
    intro w hw
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact hw (mul_eq_zero_of_right _ hz))
  map_zero' := Finsupp.ext fun w ↦ mul_zero (weight w)
  map_add' _ _ := Finsupp.ext fun _ ↦ mul_add _ _ _

@[simp] theorem weightedPullback_apply {A B : Type*} (f : B → A) (weight : B → ℤ)
    (finite : ∀ a, (f ⁻¹' {a}).Finite) (D : A →₀ ℤ) (w : B) :
    weightedPullback f weight finite D w = weight w * D (f w) := rfl

end OggCES.J0.HeightOnePullback
