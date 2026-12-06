import OggCES.GammaOneGoodHeckeBranches
import OggCES.GammaOneGeometricDilation
import OggCES.GammaOneArchimedeanOrders
import OggCES.GammaOneDiamondOrders
import Definitions.Def_ModularCurve_LaurentDescent

/-! # The geometric branches of the Hecke correspondence on X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodHecke

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier
open OggCES.J1.Fourier OggCES.J1.Dilation OggCES.J1.Cuspidal
open scoped MatrixGroups

local notation "C" => AlgebraicClosure ℚ

private def complexConstants : C →+* algebraicConstants := by
  letI : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  letI : IsAlgClosed algebraicConstants := IsAlgClosure.isAlgClosed ℚ
  exact (IsAlgClosed.lift : C →ₐ[ℚ] algebraicConstants).toRingHom

private def scalarEmbedding (N : ℕ) [NeZero N] : scalarField N →+* slashFixed (Gamma1 N) := by
  let E := (algebraicAt one_pos).comp (scalarField N).toSubfield.subtype
  have mem (x : scalarField N) : E x ∈ (slashFixed (Gamma1 N)).map tower.subtype :=
    scalarImage_le_slashFixed N ⟨x.val,x.property,rfl⟩
  let T := E.codRestrict tower fun x ↦ by
    obtain ⟨u,_,eqn⟩ := mem x
    exact eqn ▸ u.property
  exact T.codRestrict _ fun x ↦ by
    obtain ⟨u,hu,eqn⟩ := mem x
    exact (Subtype.ext eqn : u = T x) ▸ hu

/-- Geometric Fourier expansion at width one, with the algebraic constants
embedded in the full complex congruence tower. -/
def geometricEmbedding (N : ℕ) [NeZero N] : x1FunctionFieldBar N →+* slashFixed (Gamma1 N) :=
  (scalarEmbedding N).comp (laurentDescent complexConstants (x1FunctionField N))

private theorem geometricEmbedding_val (N : ℕ) [NeZero N] (x : x1FunctionFieldBar N) :
    (geometricEmbedding N x).val.val = algebraicAt one_pos (coeffMap complexConstants x.val) := rfl

theorem geometricEmbedding_rational (N : ℕ) [NeZero N] (f : x1FunctionField N) :
    geometricEmbedding N (rationalFunctionHom (x1FunctionField N) f) = towerEmbedding N f := by
  apply Subtype.ext
  apply Subtype.ext
  change algebraicAt one_pos (coeffMap complexConstants (coeffEmb C f.val)) = ambientMap f.val
  rw [coeffMap_coeffEmb_apply,algebraicAt_coeffEmb]

variable {N r : ℕ} [NeZero N] [Fact r.Prime]

/-- The Fourier function field of the intermediate Hecke correspondence. -/
abbrev mixedField (N r : ℕ) := laurentBaseChange C (x1x0FunctionFieldC ℚ N (N*r))

private def mixedEmbedding : mixedField N r →+* tower :=
  ((slashFixed (Gamma1 (r*N))).subtype.comp (geometricEmbedding (r*N))).comp
    (x1x0LevelInclBar C r (show N*r ∣ r*N by rw [Nat.mul_comm N r])).toRingHom

private theorem mixed_alpha (x : x1FunctionFieldBar N) :
    mixedEmbedding (r := r) (heckeAlphaOneBar C N r x) = (geometricEmbedding N x).val := by
  apply Subtype.ext
  change (geometricEmbedding (r*N) (x1x0LevelInclBar C r _ (heckeAlphaOneBar C N r x))).val.val =
    (geometricEmbedding N x).val.val
  rw [geometricEmbedding_val,geometricEmbedding_val,coe_x1x0LevelInclBar,coe_heckeAlphaOneBar]

private theorem mixed_beta (f : x1FunctionField N) :
    mixedEmbedding (heckeBetaOneBar C N r (rationalFunctionHom (x1FunctionField N) f)) =
      towerMultiply (Fact.out : r.Prime).pos (towerEmbedding N f).val := by
  let h : N*r ∣ r*N := (Nat.mul_comm N r) ▸ dvd_refl _
  have eqn : x1x0LevelInclBar C r h (heckeBetaOneBar C N r (rationalFunctionHom (x1FunctionField N) f)) =
      rationalFunctionHom (x1FunctionField (r*N)) (dilationPull (Fact.out : r.Prime).pos f) :=
    Subtype.ext (x1LevelSubstBar_dilationPull C f)
  change (geometricEmbedding (r*N) (x1x0LevelInclBar C r h (heckeBetaOneBar C N r _))).val = _
  rw [eqn,geometricEmbedding_rational,dilationPull_tower]

/-- Each geometric embedding of the intermediate field is evaluated on a
specified representative of the r+1 good-prime cosets. -/
def geometricBranch (good : r.Coprime N) (i : Option (ZMod r)) : mixedField N r →+* tower :=
  (modularSlash (representative good i).val).toRingHom.comp mixedEmbedding

theorem geometricBranch_alpha (good : r.Coprime N) (i : Option (ZMod r)) :
    (geometricBranch good i).comp (heckeAlphaOneBar C N r).toRingHom =
      (slashFixed (Gamma1 N)).subtype.comp (geometricEmbedding N) := by
  ext x : 1
  change modularSlash (representative good i).val (mixedEmbedding (heckeAlphaOneBar C N r x)) =
    (geometricEmbedding N x).val
  rw [mixed_alpha]
  exact (geometricEmbedding N x).property _ (representative good i).property

theorem geometricBranch_beta (good : r.Coprime N) (i : Option (ZMod r)) (f : x1FunctionField N) :
    geometricBranch good i (heckeBetaOneBar C N r (rationalFunctionHom (x1FunctionField N) f)) =
      modularSlash (representative good i).val
        (towerMultiply (Fact.out : r.Prime).pos (towerEmbedding N f).val) :=
  congrArg (modularSlash _) (mixed_beta f)

private theorem dilated_coordinate :
    towerMultiply (Fact.out : r.Prime).pos jValue =
      (dilatedJGenerator r (Fact.out : r.Prime).pos).value := by
  rw [show jValue = (dilatedJGenerator 1 one_pos).value from rfl,towerMultiply_generator]
  apply TowerGenerator.value_eq_of_function_eq
  rw [TowerGenerator.multiply_function]
  funext z
  change analyticJ (dilatePoint 1 one_pos (dilatePoint r _ z)) = analyticJ (dilatePoint r _ z)
  congr 1
  exact UpperHalfPlane.ext (by simp [dilatePoint])

/-- The geometric branches are distinct on the single function j(rz). -/
theorem geometricBranch_injective (good : r.Coprime N) : Function.Injective (geometricBranch good) := by
  intro i j eqn
  let a := representative good i
  let b := representative good j
  let y := heckeBetaOneBar C N r (rationalFunctionHom (x1FunctionField N) (rationalCoordinate N))
  have e := RingHom.congr_fun eqn y
  dsimp only [y] at e
  rw [geometricBranch_beta,geometricBranch_beta,towerEmbedding_rationalCoordinate,dilated_coordinate] at e
  let x := (dilatedJGenerator r (Fact.out : r.Prime).pos).value
  have fixed : modularSlash (a.val*b.val⁻¹) x = x := by
    rw [modularSlash_mul,show modularSlash a.val x = modularSlash b.val x from e,
      ← modularSlash_mul,mul_inv_cancel,modularSlash_one]
  have mem := (dilatedJ_fixed_iff (Fact.out : r.Prime).pos _).mp fixed
  apply (representatives good).injective
  change (QuotientGroup.mk a⁻¹ : Cosets N r) = QuotientGroup.mk b⁻¹
  apply QuotientGroup.eq.mpr
  rw [inv_inv]
  exact mem

end OggCES.J1.GoodHecke

