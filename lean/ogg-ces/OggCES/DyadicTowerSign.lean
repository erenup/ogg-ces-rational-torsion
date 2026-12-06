import OggCES.DyadicTowerSquareRoot
import OggCES.DyadicCharacterUniversality

/-! # Sign on the rational level-two square root in the modular tower -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier ModularGroup
open scoped MatrixGroups

/-- Every matrix acts on the arithmetic level-two root by the sign character. -/
theorem gammaThreeTower_transform (g : SL(2,ℤ)) :
    modularSlash g gammaThreeTower = (signCharacter tower g : tower) * gammaThreeTower := by
  let χ := signCharacter tower
  have fixed (a b : SL(2,ℤ)) : modularSlash b (χ a : tower) = (χ a : tower) := by
    change modularSlash b ((-1:tower)^(quarticExponent a).val) = (-1:tower)^(quarticExponent a).val
    rw [map_pow,map_neg,map_one]
  change modularSlash g gammaThreeTower = (χ g : tower) * gammaThreeTower
  have mem : g ∈ Subgroup.closure ({S,T} : Set SL(2,ℤ)) :=
    SpecialLinearGroup.SL2Z_generators ▸ Subgroup.mem_top g
  induction mem using Subgroup.closure_induction with
  | mem a ha =>
    rcases ha with rfl | h
    · have s : (χ S:tower) = -1 := by
        change (-1:tower)^(quarticExponent S).val = -1
        rw [quartic_S]
        exact pow_one _
      rw [s,neg_one_mul,gammaThreeTower_S]
    obtain rfl : a=T := h
    have t : (χ T:tower) = -1 := by
      change (-1:tower)^(quarticExponent T).val = -1
      rw [quartic_T]
      exact pow_one _
    rw [t,neg_one_mul,gammaThreeTower_T]
  | one => simp
  | mul g h _ _ ih jh =>
    rw [modularSlash_mul,ih,map_mul,fixed,jh,map_mul,Units.val_mul,mul_assoc]
  | inv g _ ih =>
    have e : gammaThreeTower = (χ g:tower) * modularSlash g⁻¹ gammaThreeTower := calc
      gammaThreeTower = modularSlash (g*g⁻¹) gammaThreeTower := by simp
      _ = _ := by rw [modularSlash_mul,ih,map_mul,fixed]
    calc
      modularSlash g⁻¹ gammaThreeTower =
          (χ g:tower)⁻¹ * ((χ g:tower) * modularSlash g⁻¹ gammaThreeTower) :=
            (inv_mul_cancel_left₀ (Units.ne_zero _) _).symm
      _ = _ := by rw [← e,map_inv,Units.val_inv_eq_inv_val]

end OggCES.J0.DyadicCharacter
