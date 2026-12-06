import OggCES.GammaOneCuspidalGroups
import OggCES.OpenPlaceSeparation
import Definitions.Def_AlgebraicCurve_RatFuncPlaces
import Theorems.Thm_AlgebraicCurve_Place_exists_of_valuationSubring_of_finiteDimensional
import Theorems.Thm_ModularCurve_transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC

/-! # Divisibility at valuations centered over the finite j-line of X₁ -/

noncomputable section

namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 WithZero
open scoped MatrixGroups

/-- Any integer-valued valuation trivial on the constants and bounded on j computes either
zero or an integral multiple of an order at a place over the finite j-line. -/
theorem dvd_order_of_bounded_valuation {K F : Type*} [Field K] [Field F] [Algebra K F] (j : F)
    [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F] (w : Valuation F ℤᵐ⁰)
    (constants : ∀ a : K, w (algebraMap K F a) ≤ 1) (bounded : w j ≤ 1)
    {f : F} {n : ℤ} (orders : ∀ P : Place K F, 0 ≤ P.ord j → n ∣ P.ord f) :
    n ∣ -log (w f) := by
  by_cases trivialRing : w.valuationSubring = ⊤
  · by_cases hf : f = 0
    · simp [hf]
    have all (x : F) : w x ≤ 1 := show x ∈ w.valuationSubring from trivialRing ▸ trivial
    have lower := all f⁻¹
    rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero w).mpr hf))] at lower
    simp [le_antisymm (all f) lower]
  · obtain ⟨P, hP⟩ := Place.exists_of_valuationSubring_of_finiteDimensional j w.valuationSubring constants trivialRing
    have equiv : w.IsEquiv P.adicValuation :=
      (Valuation.isEquiv_iff_valuationSubring _ _).mpr (hP.symm.trans P.adicValuation_valuationSubring.symm)
    obtain ⟨e, _, mul⟩ := OpenPlaceSeparation.order_multiplier P.heightOneSpectrum equiv
    have inside : j ∈ P.toValuationSubring := hP ▸ bounded
    rw [mul]
    exact dvd_mul_of_dvd_right (orders P (P.ord_nonneg_of_mem inside)) e

/-- The geometric function field of X₁(N) has finite degree over its actual j-coordinate. -/
theorem finite_over_geometricJ (N : ℕ) [NeZero N] :
    FiniteDimensional (IntermediateField.adjoin (AlgebraicClosure ℚ) ({geometricJ N} : Set (x1FunctionFieldBar N)))
      (x1FunctionFieldBar N) := by
  have Tmem : ModularGroup.T ∈ Gamma1 N := by rw [Gamma1_mem]; simp [ModularGroup.T]
  exact (transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
    (AlgebraicClosure ℚ) (Gamma1 N) Tmem (geometricJ N) rfl).2

/-- The open-divisor hypothesis in the Kummer criterion controls any valuation on the actual
geometric X₁ field whose centre lies over a finite j-value. -/
theorem dvd_geometric_valuation (N : ℕ) [NeZero N] (w : Valuation (x1FunctionFieldBar N) ℤᵐ⁰)
    (constants : ∀ a : AlgebraicClosure ℚ, w (algebraMap _ _ a) ≤ 1) (bounded : w (geometricJ N) ≤ 1)
    {f : x1FunctionField N} {n : ℤ} (orders : ∀ v : GeometricPlace N,
      0 ≤ v.ord (geometricJ N) → n ∣ v.ord (rationalFunctionHom (x1FunctionField N) f)) :
    n ∣ -log (w (rationalFunctionHom (x1FunctionField N) f)) := by
  let := finite_over_geometricJ N
  exact dvd_order_of_bounded_valuation (geometricJ N) w constants bounded orders

end OggCES.J1.Cuspidal
