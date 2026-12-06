import OggCES.GammaZeroDeltaCubePattern
import OggCES.IntegralEulerExponent
import OggCES.GammaZeroSignedCuspAnnihilator

/-! # The first integral Euler exponent of a signed discriminant product -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open ModularCurve UpstreamModular IntegralFourier PowerSeries
open Weierstrass

private def firstExponent : Additive (Frac 3)ˣ →+ ℤ_[3] :=
  AddMonoidHom.mk' (fun u => EulerRoot.exponents (unitPart u.toMul).val 0) (by
    intro a b
    change EulerRoot.exponents (unitPart (a.toMul*b.toMul)).val 0 = _
    rw [map_mul,Units.val_mul,EulerRoot.exponents_mul _ _ (constant_unitPart _) (constant_unitPart _)]
    rfl)

private theorem first_value (u : Additive (Frac 3)ˣ) :
    firstExponent u = -coeff 1 (unitPart u.toMul).val := by
  change EulerRoot.exponents _ 0 = _
  rw [EulerRoot.exponents_eq]
  simp [EulerRoot.partialProduct]

/-- The first normalized Euler exponent at infinity, retaining its full
three-adic value before reduction modulo three. -/
def firstThreeExponent (N : ℕ) : Functions N →+ ℤ_[3] :=
  firstExponent.comp ((padic 3).comp (fourier N))

theorem firstThreeExponent_scalar (N : ℕ) (c : ℚˣ) :
    firstThreeExponent N (.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)) = 0 := by
  exact RationalFourier.integralExponent_scalar 3 N 0 c

private def deltaIntegral : Kˣ := by
  let u := algebraMap (PowerSeries ℤ) K
  have h : dedekindEtaUnit ≠ 0 := fun eqn => one_ne_zero (constantCoeff_dedekindEtaUnit.symm.trans (eqn ▸ map_zero _))
  exact Units.mk0 (u (X*dedekindEtaUnit)) ((map_ne_zero_iff u (IsFractionRing.injective _ _)).mpr (mul_ne_zero X_ne_zero h))

private theorem delta_laurent : RationalFourier.laurent deltaIntegral.val = deltaSeries := by
  change RationalFourier.laurent (algebraMap (PowerSeries ℤ) K (X*dedekindEtaUnit)) = _
  rw [RationalFourier.laurent_series,map_mul,PowerSeries.map_X,map_mul,HahnSeries.ofPowerSeries_X]
  rfl

private theorem delta_first : firstExponent (padic 3 (.ofMul deltaIntegral)) = 24 := by
  let ι := PowerSeries.map (Int.castRingHom ℤ_[3])
  let U := ι dedekindEtaUnit
  have h : constantCoeff U = 1 := by
    change constantCoeff (PowerSeries.map _ _) = _
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,constantCoeff_dedekindEtaUnit,map_one]
  obtain ⟨a,ha⟩ := (isUnit_iff_constantCoeff.mpr (h ▸ isUnit_one) : IsUnit U)
  have norm : unitPart (padic 3 (.ofMul deltaIntegral)).toMul = a := by
    rw [← unitPart_laurent (1 : ℤ) a (ha ▸ h)]
    congr 1
    apply Units.ext
    change specialize ℤ_[3] (algebraMap (PowerSeries ℤ) K (X*dedekindEtaUnit)) = _
    rw [specialize_series,map_mul,PowerSeries.map_X,map_mul,zpow_one]
    change _ = algebraMap (Series 3) _ X * algebraMap (Series 3) _ a.val
    rw [ha]
  have cf : coeff 1 dedekindEtaUnit = -24 := by
    change coeff (0+1) (etaProd^24) = _
    rw [etaProd_eq,← EulerRoot.product_nsmul,EulerRoot.coeff_product_succ]
    simp [EulerRoot.partialProduct]
  rw [first_value,norm,ha]
  change -coeff 1 (PowerSeries.map _ dedekindEtaUnit) = _
  rw [coeff_map,cf]
  norm_num

variable (N : ℕ) [NeZero N]

/-- The ratio Δ(z)/Δ(dz) has first exponent 24 for d>1 and zero for d=1. -/
theorem deltaFourier_first (d : N.divisors) :
    firstThreeExponent N (.ofMul (deltaFourier N d)) = if d.val=1 then 0 else 24 := by
  let hd := (Nat.pos_of_dvd_of_pos (divisorDvd N d) (NeZero.pos N)).ne'
  let S := substitute d.val hd
  let b := Units.map S.toMonoidHom deltaIntegral
  let F := deltaFourier N d
  have valEq : F.val.val = deltaIntegral.val / S deltaIntegral.val := by
    let : NeZero d.val := ⟨hd⟩
    have h : ((RationalFourier.fieldEquiv N F.val : modularFunctionFieldFull N) : LaurentSeries ℚ) =
        modularUnitSeries d.val :=
      congrArg Subtype.val ((RationalFourier.fieldEquiv N).apply_symm_apply _)
    apply RationalFourier.laurent.injective
    change ((RationalFourier.fieldEquiv N F.val : modularFunctionFieldFull N) : LaurentSeries ℚ) = _
    rw [h,map_div₀,show S deltaIntegral.val = substitute d.val hd deltaIntegral.val from rfl,
      RationalFourier.laurent_substitute,delta_laurent]
    rfl
  have raw : fourier N (.ofMul F) = .ofMul deltaIntegral - .ofMul b := by
    apply Additive.toMul.injective
    apply Units.ext
    simp only [toMul_sub,toMul_ofMul,Units.val_div_eq_div_val]
    exact valEq
  change firstExponent (padic 3 (fourier N (.ofMul F))) = _
  rw [raw,map_sub,map_sub,delta_first]
  by_cases one : d.val=1
  · have eqn : b = deltaIntegral := by
      apply Units.ext
      change substitute d.val hd deltaIntegral.val = deltaIntegral.val
      simp only [one,substitute_one]
    rw [if_pos one,eqn,delta_first,sub_self]
  · have off : ¬d.val ∣ 1 := fun v => one (Nat.eq_one_of_dvd_one v)
    let U := (padic 3 (.ofMul deltaIntegral)).toMul
    have eqn : (padic 3 (.ofMul b)).toMul = Units.map (expandFrac 3 d.val hd).toMonoidHom U :=
      Units.ext (specialize_substitute 3 d.val hd deltaIntegral.val)
    rw [if_neg one,first_value,eqn,unitPart_expand]
    change 24 - -(coeff 1 (expand d.val hd (unitPart U).val)) = 24
    rw [coeff_expand_of_not_dvd _ _ _ off,neg_zero,sub_zero]

/-- For every nontrivial sign system the signed discriminant product
has first exponent −24, hence cannot be a ninth power times a rational scalar. -/
theorem signed_delta_not_ninth (level : Squarefree N) (e : ℕ → Bool)
    (negative : ∃ p ∈ N.primeFactors, e p=false) :
    let f : Functions N := ∑ d : N.divisors, divisorSign e d • Additive.ofMul (deltaFourier N d)
    firstThreeExponent N f = -24 ∧
      ∀ (c : ℚˣ) (g : Functions N), f ≠ .ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c) + (9 : ℕ) • g := by
  classical
  intro f
  obtain ⟨p,hp,np⟩ := negative
  have total : (∑ d : N.divisors, divisorSign e d) = 0 :=
    (squarefree_divisor_sign_sums N level e).1.trans (Finset.prod_eq_zero hp (by simp [primeSign,np]))
  let t : N.divisors := ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne N⟩⟩
  have eqt (d : N.divisors) : d.val=1 ↔ d=t := ⟨fun h => Subtype.ext h,fun h => h ▸ rfl⟩
  have sign : divisorSign e t = 1 := by change divisorSign e 1 = 1; simp [divisorSign]
  have first : firstThreeExponent N f = -24 := by
    change firstThreeExponent N (∑ d : N.divisors, _) = _
    rw [map_sum]
    simp only [map_zsmul,deltaFourier_first,eqt]
    have term (d : N.divisors) : divisorSign e d • (if d=t then (0:ℤ_[3]) else 24) =
        divisorSign e d • (24:ℤ_[3]) - (if d=t then 24 else 0) := by
      by_cases same : d=t
      · subst d
        simp [sign]
      · simp [same]
    simp_rw [term]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,total,zero_smul]
    simp
  refine ⟨first,fun c g eqn => ?_⟩
  have key := congrArg (firstThreeExponent N) eqn
  rw [first,map_add,firstThreeExponent_scalar,map_nsmul,zero_add,nsmul_eq_mul] at key
  have z := congrArg (PadicInt.toZModPow (p:=3) 2) key
  simp only [map_neg,map_mul,map_ofNat,map_natCast] at z
  change -(24:ZMod 9) = (9:ZMod 9)*_ at z
  rw [show (9:ZMod 9)=0 by decide,zero_mul] at z
  exact (by decide : -(24:ZMod 9) ≠ 0) z

end OggCES.J0.AtkinLehnerSigns

