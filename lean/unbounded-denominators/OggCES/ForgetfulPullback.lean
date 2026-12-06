module

public import OggCES.FourierDivisorToDisc
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

/-! Pullback along the level-forgetting map on the normalized rational affine
modular curves, including ramification on principal divisors. -/

@[expose] public section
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

include h in
theorem field_le : GlobalTate.field ℚ M hm ≤ GlobalTate.field ℚ N hn := by
  change (JFourier.generatedField ℚ M hm).toSubfield ≤ (JFourier.generatedField ℚ N hn).toSubfield
  rw [← JFourier.jField_image M hm, ← JFourier.jField_image N hn]
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,IntegralFourier.jField_mono h ha,rfl⟩

/-- The inclusion fixing the Fourier parameter and the j-coordinate. -/
def inclusion : Km →+* Kn := Subfield.inclusion (show (Km).toSubfield ≤ (Kn).toSubfield from field_le hm hn h)

theorem polynomial_compat :
    (inclusion hm hn h).comp (GlobalTate.polynomialBase ℚ M hm) =
      GlobalTate.polynomialBase ℚ N hn := by
  exact RingHom.ext fun _ ↦ Subtype.ext rfl

theorem rational_compat (x : RatFunc ℚ) :
    inclusion hm hn h (GlobalTate.rationalBase ℚ M hm x) = GlobalTate.rationalBase ℚ N hn x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective ℚ[X] x
  simp only [map_div₀]
  exact congrArg₂ (· / ·) (RingHom.congr_fun (polynomial_compat hm hn h) a)
    (RingHom.congr_fun (polynomial_compat hm hn h) b)

def polyInclusion : Km →ₐ[ℚ[X]] Kn :=
  { (inclusion hm hn h) with commutes' := RingHom.congr_fun (polynomial_compat hm hn h) }

/-- The regular pullback on the integral closures of the affine j-line. -/
def affineInclusion : Rm →ₐ[ℚ[X]] Rn := (polyInclusion hm hn h).mapIntegralClosure

theorem finite_separable :
    letI := (inclusion hm hn h).toAlgebra
    FiniteDimensional Km Kn ∧ Algebra.IsSeparable Km Kn := by
  let := (inclusion hm hn h).toAlgebra
  let : IsScalarTower (RatFunc ℚ) Km Kn :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ (rational_compat hm hn h x).symm)
  let : Module.Finite Km Kn := Module.Finite.of_restrictScalars_finite (RatFunc ℚ) Km Kn
  let : CharZero Km := charZero_of_injective_ringHom (f := GlobalTate.rationalBase ℚ M hm)
    (GlobalTate.rationalBase ℚ M hm).injective
  exact ⟨inferInstance,inferInstance⟩

theorem finite_integral :
    letI := (affineInclusion hm hn h).toRingHom.toAlgebra
    Module.Finite Rm Rn ∧ Algebra.IsIntegral Rm Rn := by
  let := (affineInclusion hm hn h).toRingHom.toAlgebra
  let : IsScalarTower ℚ[X] Rm Rn :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ ((affineInclusion hm hn h).commutes x).symm)
  let : Module.Finite Rm Rn := Module.Finite.of_restrictScalars_finite ℚ[X] Rm Rn
  exact ⟨inferInstance,inferInstance⟩

/-- Contraction of a genuine affine closed point along level forgetting. -/
def point (w : HeightOneSpectrum Rn) : HeightOneSpectrum Rm :=
  let := (affineInclusion hm hn h).toRingHom.toAlgebra
  let : Algebra.IsIntegral Rm Rn := (finite_integral hm hn h).2
  w.under Rm

def ramification (w : HeightOneSpectrum Rn) : ℕ :=
  let := (affineInclusion hm hn h).toRingHom.toAlgebra
  w.asIdeal.ramificationIdx Rm

/-- The ramification index multiplies the order at the image point. -/
theorem pull_order (w : HeightOneSpectrum Rn) (x : Km) :
    -log (w.valuation Kn (inclusion hm hn h x)) =
      (ramification hm hn h w : ℤ) * -log ((point hm hn h w).valuation Km x) := by
  let := (inclusion hm hn h).toAlgebra
  let := (affineInclusion hm hn h).toRingHom.toAlgebra
  let := ((inclusion hm hn h).comp (algebraMap Rm Km)).toAlgebra
  let towerField : IsScalarTower Rm Km Kn := IsScalarTower.of_algebraMap_eq' rfl
  let towerRing : IsScalarTower Rm Rn Kn := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.IsTorsionFree Rm Rn := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun x y e ↦ Subtype.ext ((inclusion hm hn h).injective (congrArg Subtype.val e)))
  let : w.asIdeal.LiesOver (point hm hn h w).asIdeal := ⟨rfl⟩
  have e := @HeightOneSpectrum.valuation_liesOver Rm Km Kn Rn _ _ _ _ _ _ _ _ _ _ _ _ towerField _ _ towerRing (point hm hn h w) w _ x
  change -log (w.valuation Kn (algebraMap Km Kn x)) = _
  rw [← e,log_pow,nsmul_eq_mul,mul_neg]
  rfl

/-- Every fiber of the forgetful map on the affine normalizations is finite. -/
theorem finite_fiber (v : HeightOneSpectrum Rm) : ((point hm hn h) ⁻¹' {v}).Finite := by
  obtain ⟨a,ha,na⟩ := v.asIdeal.ne_bot_iff.mp v.ne_bot
  let b := affineInclusion hm hn h a
  have nb : b ≠ 0 := by
    intro e
    apply na
    apply Subtype.ext
    have eq : inclusion hm hn h a.val = 0 := congrArg Subtype.val e
    exact (map_eq_zero (inclusion hm hn h)).mp eq
  apply (Ideal.finite_factors (I := Ideal.span {b}) (by simpa [Ideal.span_singleton_eq_bot] using nb)).subset
  intro w hw
  obtain rfl : point hm hn h w = v := hw
  exact Ideal.dvd_span_singleton.mpr ha

/-- Pullback of open divisors, weighted by the actual integer ramification indices. -/
def pullDivisor : (HeightOneSpectrum Rm →₀ ℤ) →+ (HeightOneSpectrum Rn →₀ ℤ) where
  toFun D := Finsupp.ofSupportFinite (fun w ↦ (ramification hm hn h w : ℤ) * D (point hm hn h w)) (by
    apply (D.support.finite_toSet.preimage' (fun v _ ↦ finite_fiber hm hn h v)).subset
    intro w hw
    by_contra z
    apply hw
    exact mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp z))
  map_zero' := by ext w; change _ * (0 : ℤ) = 0; rw [mul_zero]
  map_add' b c := Finsupp.ext fun _ ↦ mul_add _ _ _

/-- Pullback on Fourier functions along level forgetting, with unchanged parameter. -/
def pullFunctions (h : M ∣ N) : IntegralFourier.Functions M →+ IntegralFourier.Functions N :=
  (Units.map (Subfield.inclusion (IntegralFourier.jField_mono h)).toMonoidHom).toAdditive

/-- The actual open principal divisor commutes with the forgetful pullback. -/
theorem pull_principal (u : IntegralFourier.Functions M) :
    FourierDivisor.openDivisor hn (pullFunctions h u) = pullDivisor hm hn h (FourierDivisor.openDivisor hm u) := by
  ext w
  exact pull_order hm hn h w (FourierDivisor.function hm u.toMul.val)

end OggCES.J0.Forgetful
