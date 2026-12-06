import OggCES.GammaOneDegeneracyOpen
import Theorems.Thm_ModularCurve_ord_heckeAlphaC_jGeomGen_neg_iff_ord_heckeBetaC_jGeomGen_neg

/-! # Open points and modular units under prime degeneracy on X₁ -/

noncomputable section

namespace OggCES.J1.Dilation

open ModularCurve AlgebraicCurve OggCES.J1.Cuspidal
open P2MW.S_ModularCurve_ord_heckeAlphaC_jGeomGen_neg_iff_ord_heckeBetaC_jGeomGen_neg.CuspsLegsE4
local notation "C" => AlgebraicClosure ℚ

/-- Both legs of the prime substitution preserve the complement of the cusps,
including at primes dividing the lower level. -/
theorem geometric_open_substitution_iff {M p : ℕ} [NeZero M] [Fact p.Prime] [NeZero (p*M)]
    (h : M*p ∣ p*M) (w : GeometricPlace (p*M)) (integ : (x1LevelSubstBar C p h).toRingHom.IsIntegral) :
    0 ≤ (w.restrictAlong (x1LevelSubstBar C p h) integ).ord (geometricJ M) ↔
      0 ≤ w.ord (geometricJ (p*M)) := by
  refine ⟨geometric_open_over_substitution h w integ,?_⟩
  intro interior
  let β := x1LevelSubstBar C p h
  let z := β (geometricJ M)
  obtain ⟨data,_⟩ := exists_modularPolynomialData_evalSymm p
  have value : z.val = jqNModC C p := coe_x1LevelSubstBar_of C p h (prime_beta_defined M p) _
  have integral : IsIntegral (Algebra.adjoin C ({geometricJ (p*M)} : Set ↥(x1FunctionFieldBar (p*M)))) z :=
    isIntegral_adjoin_of_eval₂_eq_zero C _ data.Φ data.monic _ _ (by
      change data.Φ.eval₂ (Polynomial.aeval (R := ℤ) (jqModC C)).toRingHom z.val = 0
      rw [value]
      exact eval₂_aeval_jqModC_jqNModC_eq_zero C p data)
  have reg := w.ord_nonneg_of_mem (w.mem_toValuationSubring_of_isIntegral_adjoin
    (w.mem_toValuationSubring_of_ord_nonneg_alt (geometricJ_ne_zero (p*M)) interior) integral)
  change 0 ≤ w.ord (β (geometricJ M)) at reg
  rw [w.ord_restrictAlong β integ] at reg
  have pos : 0 < w.ramificationIndexAlong β := by
    let _ := algebraAlong β
    let _ := isScalarTower_along β
    let _ := isIntegral_along β integ
    exact w.ramificationIndex_pos
  exact nonneg_of_mul_nonneg_right reg (by exact_mod_cast pos)

/-- A rational modular unit at level M pulls back to a rational modular unit
at level pM in the original Fourier coordinate q ↦ qᵖ. -/
theorem dilationPull_open_unit {M p : ℕ} [NeZero M] [Fact p.Prime] [NeZero (p*M)]
    (u : x1FunctionField M) (unit : ∀ v : GeometricPlace M, 0 ≤ v.ord (geometricJ M) →
      v.ord (rationalFunctionHom (x1FunctionField M) u) = 0)
    (w : GeometricPlace (p*M)) (hw : 0 ≤ w.ord (geometricJ (p*M))) :
    w.ord (rationalFunctionHom (x1FunctionField (p*M))
      (dilationPull (Fact.out : p.Prime).pos u)) = 0 := by
  let h : M*p ∣ p*M := (Nat.mul_comm M p) ▸ dvd_refl _
  let β := x1LevelSubstBar C p h
  have integ : β.toRingHom.IsIntegral := by
    let _ := algebraAlong β
    let _ : Module.Finite ↥(x1FunctionFieldBar M) ↥(x1FunctionFieldBar (p*M)) := finiteAlong_prime_substitution C h
    exact fun x ↦ IsIntegral.of_finite _ x
  have compat : β (rationalFunctionHom (x1FunctionField M) u) =
      rationalFunctionHom (x1FunctionField (p*M)) (dilationPull (Fact.out : p.Prime).pos u) :=
    Subtype.ext (x1LevelSubstBar_dilationPull C u)
  rw [← compat,w.ord_restrictAlong β integ,unit _ ((geometric_open_substitution_iff h w integ).mpr hw),mul_zero]

end OggCES.J1.Dilation

