import OggCES.ForgetfulNormalization
import OggCES.HeightOneFibers
import OggCES.HeightOnePullback

/-!
# The forgetful pullback on open divisors

The height-one prime above each closed point contributes its ramification
index to the pullback of a principal divisor.
-/

noncomputable section

set_option maxHeartbeats 1200000

namespace OggCES.J0.Forgetful

open IsDedekindDomain Polynomial WithZero
open scoped Polynomial RatFunc

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable {M N : ℕ} (hm : M ≠ 0) (hn : N ≠ 0) (h : M ∣ N)

local notation "Km" => GlobalTate.field ℚ M hm
local notation "Kn" => GlobalTate.field ℚ N hn
local notation "Rm" => GlobalTate.affineRing ℚ M hm
local notation "Rn" => GlobalTate.affineRing ℚ N hn

private theorem inclusion_subtype_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {A B : Subfield K} {C D : Subfield L} (ab : A ≤ B) (cd : C ≤ D)
    (ac : ∀ x : A, f x.val ∈ C) (bd : ∀ y : B, f y.val ∈ D) (x : A) :
    Subfield.inclusion cd (⟨f x.val, ac x⟩ : C) =
      (⟨f (Subfield.inclusion ab x).val, bd _⟩ : D) := rfl

/-- Level forgetting preserves the Laurent expansion of a Fourier function. -/
theorem inclusion_function (x : IntegralFourier.jField M) :
    inclusion hm hn h (FourierDivisor.function hm x) =
      FourierDivisor.function hn
        (Subfield.inclusion (S := IntegralFourier.jField M) (T := IntegralFourier.jField N)
          (IntegralFourier.jField_mono h) x) :=
  inclusion_subtype_map (JFourier.asLaurent ℚ)
    (A := IntegralFourier.jField M) (B := IntegralFourier.jField N)
    (C := (Km).toSubfield) (D := (Kn).toSubfield)
    (IntegralFourier.jField_mono h) (field_le hm hn h)
    (JFourier.jField_mem_after_baseChange ℚ M hm) (JFourier.jField_mem_after_baseChange ℚ N hn) x

/-- Contraction of a genuine affine closed point along level forgetting. -/
def point (w : HeightOneSpectrum Rn) : HeightOneSpectrum Rm :=
  let := (affineInclusion hm hn h).toRingHom.toAlgebra
  let : Algebra.IsIntegral Rm Rn := (finite_integral hm hn h).2
  w.under Rm

def ramification (w : HeightOneSpectrum Rn) : ℕ :=
  let := (affineInclusion hm hn h).toRingHom.toAlgebra
  (point hm hn h w).asIdeal.ramificationIdx' w.asIdeal

/-- The ramification index multiplies the order at the image point. -/
theorem pull_order (w : HeightOneSpectrum Rn) (x : Km) :
    -log (w.valuation Kn (inclusion hm hn h x)) =
      (ramification hm hn h w : ℤ) * -log ((point hm hn h w).valuation Km x) :=
  HeightOnePullback.neg_log_map (affineInclusion hm hn h).toRingHom
    (inclusion hm hn h) (affine_square hm hn h) (point hm hn h w) w rfl x

/-- Every fiber of the forgetful map on the affine normalizations is finite. -/
theorem finite_fiber (v : HeightOneSpectrum Rm) : ((point hm hn h) ⁻¹' {v}).Finite := by
  refine IsDedekindDomain.HeightOneSpectrum.finite_fiber_of_comap (affineInclusion hm hn h).toRingHom ?_ (point hm hn h) (fun _ ↦ rfl) v
  intro a b eqn
  exact Subtype.ext ((inclusion hm hn h).injective (congrArg Subtype.val eqn))

/-- Pullback of integer coefficient functions along a map with finite fibers,
weighted at each point of the source. -/
abbrev weightedPullback {A B : Type*} (f : B → A) (weight : B → ℤ)
    (finite : ∀ a, (f ⁻¹' {a}).Finite) : (A →₀ ℤ) →+ (B →₀ ℤ) :=
  HeightOnePullback.weightedPullback f weight finite

/-- Pullback of open divisors, weighted by the actual integer ramification indices. -/
def pullDivisor : (HeightOneSpectrum Rm →₀ ℤ) →+ (HeightOneSpectrum Rn →₀ ℤ) :=
  weightedPullback (point hm hn h)
    (fun w ↦ (ramification hm hn h w : ℤ)) (finite_fiber hm hn h)

@[simp] theorem pullDivisor_apply (D : HeightOneSpectrum Rm →₀ ℤ) (w : HeightOneSpectrum Rn) :
    pullDivisor hm hn h D w = (ramification hm hn h w : ℤ) * D (point hm hn h w) :=
  HeightOnePullback.weightedPullback_apply _ _ (finite_fiber hm hn h) D w

/-- Pullback on Fourier functions along level forgetting, with unchanged parameter. -/
def pullFunctions (h : M ∣ N) : IntegralFourier.Functions M →+ IntegralFourier.Functions N :=
  (Units.map (Subfield.inclusion (S := IntegralFourier.jField M) (T := IntegralFourier.jField N)
    (IntegralFourier.jField_mono h)).toMonoidHom).toAdditive

/-- The actual open principal divisor commutes with the forgetful pullback. -/
theorem pull_principal (u : IntegralFourier.Functions M) :
    FourierDivisor.openDivisor hn (pullFunctions h u) = pullDivisor hm hn h (FourierDivisor.openDivisor hm u) := by
  apply Finsupp.ext
  intro w
  simp only [pullDivisor_apply, FourierDivisor.openDivisor_apply]
  have e := pull_order hm hn h w (FourierDivisor.function hm u.toMul.val)
  rw [inclusion_function] at e
  exact e

end OggCES.J0.Forgetful
