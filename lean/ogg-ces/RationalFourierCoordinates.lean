/-
SPDX-License-Identifier: Apache-2.0
-/
import OggCES.IntegralFourier
import Theorems.Thm_ModularCurve_eisenstein4_cube_sub_mk_sq

/-!
# Integral Fourier coordinates of the rational modular function field

The FLT discriminant identity identifies the two definitions of the Fourier
expansion of j over the integers. The resulting field isomorphism respects
every substitution q ↦ qᵈ.
-/

noncomputable section

namespace OggCES.J0.RationalFourier

open IntegralFourier ModularCurve PowerSeries

/-- Laurent expansion at infinity of a fraction of integral power series. -/
def laurent : K →+* LaurentSeries ℚ :=
  (IsFractionRing.lift (g := HahnSeries.ofPowerSeries ℤ ℚ)
    HahnSeries.ofPowerSeries_injective).comp (specialize ℚ)

@[simp] theorem laurent_series (f : PowerSeries ℤ) :
    laurent (algebraMap _ K f) = HahnSeries.ofPowerSeries ℤ ℚ (f.map (Int.castRingHom ℚ)) := by
  rw [laurent, RingHom.comp_apply, specialize_series, IsFractionRing.lift_algebraMap]

theorem integral_j_fraction :
    j = algebraMap _ K ModularCurve.jNum / algebraMap (PowerSeries ℤ) K X := by
  have h4 : ModularCurve.eisenstein4 = e4 := by
    ext n
    simp [ModularCurve.eisenstein4, e4, ArithmeticFunction.sigma_apply]
  have h6 : (PowerSeries.mk fun n => if n = 0 then 1 else
      -504 * ∑ d ∈ n.divisors, (d : ℤ) ^ 5) = e6 := by
    ext n
    simp [e6, ArithmeticFunction.sigma_apply]
  have delta : e4 ^ 3 - e6 ^ 2 = 1728 * (X * dedekindEtaUnit) := by
    simpa only [h4, h6] using eisenstein4_cube_sub_mk_sq
  let i := algebraMap (PowerSeries ℤ) K
  have hX : i X ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr X_ne_zero
  have hunit : i dedekindEtaUnit * i dedekindEtaUnitInv = 1 := by
    rw [← map_mul, dedekindEtaUnit_mul_inv, map_one]
  have heta : i dedekindEtaUnit ≠ 0 := left_ne_zero_of_mul (hunit.trans_ne one_ne_zero)
  change (1728 : K) * i (e4 ^ 3) / i (e4 ^ 3 - e6 ^ 2) = i ModularCurve.jNum / i X
  rw [delta, ModularCurve.jNum, h4, map_mul, map_ofNat, map_mul, map_mul]
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero hX heta)) hX).mpr
  calc
    1728 * i (e4 ^ 3) * i X =
        (1728 * i (e4 ^ 3) * i X) * (i dedekindEtaUnit * i dedekindEtaUnitInv) := by
      rw [hunit, mul_one]
    _ = _ := by ring

@[simp] theorem laurent_j : laurent j = ModularCurve.jq := by
  rw [integral_j_fraction, map_div₀, laurent_series, laurent_series, PowerSeries.map_X,
    HahnSeries.ofPowerSeries_X, div_eq_mul_inv, HahnSeries.inv_single, inv_one, ModularCurve.jq,
    ModularCurve.jNumQ, mul_comm]

theorem qExpand_ofPowerSeries (L : Type*) [Field L] (d : ℕ) [NeZero d] (f : PowerSeries L) :
    ModularCurve.qExpand L d (HahnSeries.ofPowerSeries ℤ L f) =
      HahnSeries.ofPowerSeries ℤ L (expand d (NeZero.ne d) f) := by
  ext i
  by_cases h : (d : ℤ) ∣ i
  · obtain ⟨u, rfl⟩ := h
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

/-- Substitution commutes with the Laurent expansion of the whole fraction field. -/
theorem laurent_substitute (d : ℕ) [NeZero d] (f : K) :
    laurent (substitute d (NeZero.ne d) f) = ModularCurve.qExpand ℚ d (laurent f) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) f
  simp only [map_div₀, substitute_series, laurent_series, PowerSeries.map_expand,
    qExpand_ofPowerSeries]

private theorem rat_mem {L : Type*} [Field L] [CharZero L] (ρ : ℚ →+* L)
    (S : Subfield L) (c : ℚ) : ρ c ∈ S := by
  rw [Subsingleton.elim ρ (Rat.castHom L)]
  exact SubfieldClass.ratCast_mem S c

/-- The entire divisor-indexed function field in the definition of the modular
Jacobian is the image of the integral Fourier field. -/
theorem field_image (N : ℕ) [NeZero N] :
    (jField N).map laurent = (ModularCurve.modularFunctionFieldFull N).toSubfield := by
  let : CharZero (LaurentSeries ℚ) := charZero_of_injective_ringHom
    (f := (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) HahnSeries.C_injective
  apply le_antisymm
  · rw [Subfield.map_le_iff_le_comap]
    apply Subfield.closure_le.mpr
    rintro _ ⟨d, h, hd, rfl⟩
    let : NeZero d := ⟨h⟩
    change laurent (substitute d h j) ∈ ModularCurve.modularFunctionFieldFull N
    rw [laurent_substitute, laurent_j]
    exact ModularCurve.jqd_mem_full N hd
  · rw [ModularCurve.modularFunctionFieldFull, IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    rintro _ (⟨c, rfl⟩ | ⟨d, hd, hdN, rfl⟩)
    · exact rat_mem _ _ c
    · let : NeZero d := hd
      exact ⟨_, jField_generator (NeZero.ne d) hdN, (laurent_substitute d j).trans
        (congrArg (ModularCurve.qExpand ℚ d) laurent_j)⟩

/-- Fourier expansion as an isomorphism to the actual rational modular function field. -/
def fieldEquiv (N : ℕ) [NeZero N] : jField N ≃+* ModularCurve.modularFunctionFieldFull N := by
  let h : jField N →+* ModularCurve.modularFunctionFieldFull N :=
    (laurent.comp (jField N).subtype).codRestrict _ (fun x => by
      change laurent x.val ∈ (ModularCurve.modularFunctionFieldFull N).toSubfield
      rw [← field_image]
      exact ⟨_, x.property, rfl⟩)
  refine RingEquiv.ofBijective h ⟨h.injective, ?_⟩
  intro y
  have hy : y.val ∈ (jField N).map laurent := (field_image N).symm ▸ y.property
  obtain ⟨x, hx, eq⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext eq⟩

@[simp] theorem coe_fieldEquiv (N : ℕ) [NeZero N] (f : jField N) :
    ((fieldEquiv N f : ModularCurve.modularFunctionFieldFull N) : LaurentSeries ℚ) =
      laurent f.val := rfl

end OggCES.J0.RationalFourier
