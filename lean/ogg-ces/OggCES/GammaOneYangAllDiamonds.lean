import OggCES.GammaOneYangIndependence
import OggCES.GammaOneRationalDiamondCusps

/-! # Diamond translates of every single powered Yang unit -/

noncomputable section
namespace OggCES.J1.Yang

open ModularCurve CongruenceSubgroup OggCES.J0 OggCES.J1.Cuspidal
open CongruenceFourier UpperHalfPlane ModularForm
open scoped MatrixGroups

variable {N : ℕ} [NeZero N]

private theorem pullback_basis_of_residue (odd : Odd N) (a b : ↥(indices N)) (d : (ZMod N)ˣ)
    (res : (a.val : ZMod N) * d.val = b.val) :
    Diamond.pullback N d⁻¹ (basisUnit odd a).val = (basisUnit odd b).val := by
  have cop := ZMod.val_coe_unit_coprime d
  obtain ⟨γ,mem,topLeft⟩ :=
    P2MW.S_ModularCurve_exists_monoidHom_diamondAut_mem_xHFunctionField_iff.X1DiamondGalois.exists_gamma0_apply_eq cop
  apply (Fourier.towerEmbedding N).injective
  apply Subtype.ext
  rw [Diamond.pullback,inv_inv,Diamond.tower_diamondAut N cop mem topLeft]
  simp only [basisUnit,towerEmbedding_rationalFunction,modularSlash_value]
  apply TowerGenerator.value_eq_of_function_eq
  funext z
  rw [TowerGenerator.slash_f,SL_slash_apply,neg_zero,zpow_zero,mul_one]
  change product N _ (singlePower N a.val) (γ • z) = product N _ (singlePower N b.val) z
  rw [singlePower_product a.property,singlePower_product b.property,factor_power_slash a.val γ mem]
  have hb := Finset.mem_Icc.mp (show b.val ∈ Finset.Icc 1 ((N-1)/2) from b.property)
  have eqn : (((a.val:ℤ)*γ 0 0 : ℤ) : ZMod N) = b.val := by
    rw [Int.cast_mul,Int.cast_natCast,topLeft,ZMod.natCast_zmod_val,res]
  rw [eqn,ZMod.val_natCast_of_lt (by omega : b.val < N)]

/-- The action of the inverse diamond on E_a^(12N) sends its label to
the signed residue class of da at every positive odd level. -/
theorem pullback_basis_of_signed_residue (odd : Odd N) (a b : ↥(indices N)) (d : (ZMod N)ˣ)
    (res : (a.val : ZMod N) * d.val = b.val ∨ (a.val : ZMod N) * d.val = -(b.val : ZMod N)) :
    Diamond.pullback N d⁻¹ (basisUnit odd a).val = (basisUnit odd b).val := by
  rcases res with pos|neg
  · exact pullback_basis_of_residue odd a b d pos
  · have eqn := pullback_basis_of_residue odd a b (-d) (by rw [Units.val_neg,mul_neg,neg,neg_neg])
    simpa only [inv_neg,Diamond.pullback_neg] using eqn

end OggCES.J1.Yang

