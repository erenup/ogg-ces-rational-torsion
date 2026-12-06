import OggCES.GammaOneGoodHeckeProduct
import OggCES.CubicFractionalShift

/-! # The translated branches of the rational multiplicative Hecke operator on X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodHecke

open CongruenceSubgroup ModularCurve OggCES.J0 CongruenceFourier
open OggCES.J1.Fourier UpperHalfPlane ModularGroup ModularForm Function
open scoped MatrixGroups

variable {N r : ℕ} [Fact r.Prime] (cop : r.Coprime N)

/-- On the full tower the translated coset, after its diamond correction, acts by (z+j)/r. -/
theorem translated_branch (j : ZMod r) (x : tower) :
    modularSlash (representative cop (some j)).val
      (towerMultiply (Fact.out : r.Prime).pos (modularSlash (correction cop)⁻¹ x)) =
    modularSlash (T ^ (j.val : ℤ)) (towerDivide (Fact.out : r.Prime).pos x) := by
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective x
  rw [modularSlash_value,towerMultiply_generator,modularSlash_value,towerDivide_generator,modularSlash_value]
  apply TowerGenerator.value_eq_of_function_eq
  rw [TowerGenerator.slash_f,TowerGenerator.multiply_function,TowerGenerator.slash_f,TowerGenerator.slash_f]
  funext z
  simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one,comp_apply]
  change i.f ((correction cop)⁻¹ • dilatePoint r _ ((representative cop (some j)).val • z)) =
    i.f (dividePoint _ (T ^ (j.val : ℤ) • z))
  rw [translated_point,inv_smul_smul]
  apply congrArg i.f
  apply UpperHalfPlane.ext
  change ((z : ℂ) + j.val) / r = ((T ^ (j.val : ℤ) • z : ℍ) : ℂ) / r
  rw [coe_T_zpow_smul_eq]
  simp

omit [Fact r.Prime] in
private theorem correction_inverse_pullback [NeZero N] (f : x1FunctionField N) :
    (towerEmbedding N (Diamond.pullback N (ZMod.unitOfCoprime r cop) f)).val =
      modularSlash (correction cop)⁻¹ (towerEmbedding N f).val := by
  apply Diamond.tower_pullback N _ (inv_mem (correction_mem cop))
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  exact (correction_topLeft cop).trans (ZMod.coe_unitOfCoprime r cop).symm

set_option maxHeartbeats 1400000 in
/-- The Fourier tower of the rational function Tᵣf consists of the r translated
branches and the dilated branch of ⟨r⟩f, for every positive level prime to r. -/
theorem tower_onFunctions [NeZero N] (f : x1FunctionField N) :
    (towerEmbedding N (onFunctions cop f)).val =
      towerMultiply (Fact.out : r.Prime).pos
          (towerEmbedding N (Diamond.pullback N (ZMod.unitOfCoprime r cop) f)).val *
        ∏ j : ZMod r, modularSlash (T ^ (j.val : ℤ)) (towerDivide (Fact.out : r.Prime).pos
          (towerEmbedding N f).val) := by
  let a := (towerEmbedding N (Diamond.pullback N (ZMod.unitOfCoprime r cop) f)).val
  let b := (towerEmbedding N f).val
  let h := (Fact.out : r.Prime).pos
  have term (j : ZMod r) : modularSlash (representative cop (some j)).val (towerMultiply h a) =
      modularSlash (T ^ (j.val : ℤ)) (towerDivide h b) := by
    change modularSlash (representative cop (some j)).val (towerMultiply h
      (towerEmbedding N (Diamond.pullback N (ZMod.unitOfCoprime r cop) f)).val) = _
    rw [correction_inverse_pullback]
    exact translated_branch cop j b
  rw [tower_onFunctions_cosets,Fintype.prod_option]
  change modularSlash 1 (towerMultiply h a) *
    (∏ j : ZMod r, modularSlash (representative cop (some j)).val (towerMultiply h a)) = _
  rw [modularSlash_one]
  exact congrArg (fun y : tower ↦ towerMultiply h a * y) (Finset.prod_congr rfl (fun j _ ↦ term j))

theorem onFunctions_ne_zero [NeZero N] {f : x1FunctionField N} (hf : f ≠ 0) :
    onFunctions cop f ≠ 0 := by
  exact (Units.map (onFunctions cop) (Units.mk0 f hf)).ne_zero

end OggCES.J1.GoodHecke

