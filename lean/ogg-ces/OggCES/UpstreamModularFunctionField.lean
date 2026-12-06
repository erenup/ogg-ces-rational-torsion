import OggCES.UpstreamFLT.Def_ModularCurve_JqCoeff
import OggCES.UpstreamFLT.Def_ModularCurve_LaurentCoeff
import OggCES.GlobalTateCenter
import OggCES.JFieldIdentification
import OggCES.FourierTensorBaseChange

/-! Identification of the Laurent coordinates with the modular function fields
used for the modular Jacobians in the FLT dependency. -/

section
noncomputable section

namespace OggCES.J0.UpstreamModular

open ModularCurve PowerSeries
open scoped PowerSeries.WithPiTopology

theorem eisenstein4_eq : ModularCurve.eisenstein4 = IntegralFourier.e4 := by
  ext n
  simp [ModularCurve.eisenstein4, IntegralFourier.e4, ArithmeticFunction.sigma_apply]

theorem etaProd_eq : ModularCurve.etaProd = EulerRoot.product (fun _ ↦ (1 : ℤ)) := by
  apply HasProd.tprod_eq
  have one (n : ℕ) : EulerRoot.factor n (1 : ℤ) = 1 - PowerSeries.X ^ (n + 1) := by
    simpa using EulerRoot.factor_nat (R := ℤ) n 1
  simpa only [one] using EulerRoot.hasProd_factor (fun _ ↦ (1 : ℤ))

theorem jNum_eq : ModularCurve.jNum = JFourier.unitSeries := by
  rw [ModularCurve.jNum, JFourier.unitSeries, eisenstein4_eq]
  congr 1
  let a := ModularCurve.dedekindEtaUnit
  have pos : a = EulerRoot.product (fun _ ↦ (24 : ℤ)) := by
    rw [show a = ModularCurve.etaProd ^ 24 from rfl, etaProd_eq,
      ← EulerRoot.product_nsmul]; simp
  have hp : a * EulerRoot.product (fun _ ↦ (-24 : ℤ)) = 1 := by
    rw [pos, ← EulerRoot.product_add]; norm_num
  have hu : IsUnit a := PowerSeries.isUnit_iff_constantCoeff.mpr
    (ModularCurve.constantCoeff_dedekindEtaUnit ▸ isUnit_one)
  exact hu.mul_right_inj.mp (ModularCurve.dedekindEtaUnit_mul_inv.trans hp.symm)

theorem qExpand_ofPowerSeries (k : Type*) [Field k] (d : ℕ) [NeZero d] (f : PowerSeries k) :
    ModularCurve.qExpand k d (HahnSeries.ofPowerSeries ℤ k f) =
      HahnSeries.ofPowerSeries ℤ k (expand d (NeZero.ne d) f) := by
  ext i
  by_cases h : (d : ℤ) ∣ i
  · obtain ⟨u,rfl⟩ := h
    rw [ModularCurve.qExpand_coeff_mul]
    rcases le_or_gt 0 u with hu | hu
    · lift u to ℕ using hu
      rw [← Nat.cast_mul, HahnSeries.ofPowerSeries_apply_coeff,
        HahnSeries.ofPowerSeries_apply_coeff, coeff_expand_mul]
    · rw [ModularCurve.ofPowerSeries_coeff_of_neg _ hu,
        ModularCurve.ofPowerSeries_coeff_of_neg _ (mul_neg_of_pos_of_neg
          (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)) hu)]
  · rw [ModularCurve.qExpand_coeff_of_not_dvd d _ h]
    rcases le_or_gt 0 i with hi | hi
    · lift i to ℕ using hi
      rw [HahnSeries.ofPowerSeries_apply_coeff, coeff_expand_of_not_dvd]
      exact_mod_cast h
    · rw [ModularCurve.ofPowerSeries_coeff_of_neg _ hi]

theorem dilated_j (k : Type*) [Field k] [CharZero k] (d : ℕ) [NeZero d] :
    ModularCurve.jqNModC k d = GlobalTate.jN k d (NeZero.ne d) := by
  rw [ModularCurve.jqNModC, ModularCurve.jqModC, map_mul, ModularCurve.qExpand_single,
    qExpand_ofPowerSeries, jNum_eq, GlobalTate.jN, JFourier.asLaurent_dilated,
    HahnSeries.ofPowerSeries_X, ← RatFunc.single_one_eq_pow, div_eq_mul_inv,
    HahnSeries.inv_single, inv_one, mul_neg_one, mul_comm]
  congr 2
  simp only [PowerSeries.map_expand]

theorem j_eq (k : Type*) [Field k] [CharZero k] :
    ModularCurve.jqModC k = GlobalTate.j k := by
  simpa [GlobalTate.jN, GlobalTate.j, IntegralFourier.substitute_one] using dilated_j k 1

/-- Equality as subfields of the very same Laurent series field. -/
theorem endpoint_field (k : Type*) [Field k] [CharZero k] (N : ℕ) [NeZero N] :
    ModularCurve.modularFunctionFieldC k N = GlobalTate.field k N (NeZero.ne N) := by
  unfold ModularCurve.modularFunctionFieldC GlobalTate.field JFourier.generatedField
  rw [j_eq, dilated_j]

/-- All divisor-indexed Laurent generators lie in the two-generator field. -/
theorem rational_field (N : ℕ) [NeZero N] :
    modularFunctionFieldFull N = GlobalTate.field ℚ N (NeZero.ne N) := by
  apply le_antisymm
  · rw [modularFunctionFieldFull, IntermediateField.adjoin_le_iff]
    rintro _ ⟨d, hd, hdN, rfl⟩
    let := hd
    change jqNModC ℚ d ∈ _
    rw [dilated_j]
    exact JFourier.intermediate_j_mem N (NeZero.ne N) (NeZero.ne d) hdN
  · rw [← endpoint_field]
    exact modularFunctionField_le_full N

theorem coeffEmb_eq (k : Type*) [Field k] [CharZero k] :
    coeffEmb k = FourierBaseChange.coefficients k := by
  apply RingHom.ext
  intro x
  ext i
  exact DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ k) (Rat.castHom k)) (x.coeff i)

/-- Base change of the full rational field used in the definition of JZero. -/
theorem geometric_field (k : Type*) [Field k] [CharZero k] (N : ℕ) [NeZero N] :
    laurentBaseChange k (modularFunctionFieldFull N) = GlobalTate.field k N (NeZero.ne N) := by
  apply le_antisymm
  · rw [laurentBaseChange, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x,hx,rfl⟩
    rw [rational_field] at hx
    change x ∈ (JFourier.generatedField ℚ N (NeZero.ne N)).toSubfield at hx
    rw [← JFourier.jField_image] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [coeffEmb_eq, FourierBaseChange.coefficients_asLaurent]
    exact JFourier.jField_mem_after_baseChange k N (NeZero.ne N) ⟨y,hy⟩
  · unfold GlobalTate.field JFourier.generatedField
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | h)
    · rw [← FourierBaseChange.coefficients_asLaurent, ← coeffEmb_eq]
      apply coeffEmb_mem_laurentBaseChange
      change GlobalTate.j ℚ ∈ _
      rw [← j_eq]
      exact modularFunctionField_le_full N (jq_mem N)
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [← FourierBaseChange.coefficients_asLaurent, ← coeffEmb_eq]
      apply coeffEmb_mem_laurentBaseChange
      change GlobalTate.jN ℚ N (NeZero.ne N) ∈ _
      rw [← dilated_j]
      exact modularFunctionField_le_full N (jqN_mem N)

end OggCES.J0.UpstreamModular
