import OggCES.DyadicDivisorLine
import OggCES.DyadicModularRadicand
import Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidal

/-! # The dyadic Poincaré line and its radicand on the same modular curve -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
open NeronModelInfra GoodReductionJacobian IsLocalRing AlgebraicCurve OggCES.DyadicClosure
open scoped MonoidalCategory
local prefix:max "↧" => CommRingCat.of

namespace OggCES.DyadicPicard
variable {R : Type} [CommRing R] {X : Scheme.{0}} {c : X ⟶ Spec ↧R}
  {ε : SchemeHomOver (𝟙 _) c}

/-- The original curve is canonically isomorphic to its base change along
the structure map of the base to itself. -/
def integralBaseIso (c : X ⟶ Spec ↧R) : X ≅ pullback c (affineBase R R) := by
  haveI : IsIso (affineBase R R) := by
    rw [show affineBase R R = 𝟙 _ from Spec.map_id _]
    infer_instance
  exact (asIso (pullback.fst c (affineBase R R))).symm

/-- Regard the relative Picard bundle at an R-point as a bundle on X. -/
def curveLine (E : RigidifiedLineBundle c ε (affineBase R R)) : X.Modules :=
  (Scheme.Modules.pullback (integralBaseIso c).hom).obj E.L

/-- Formation of this line bundle commutes with every test fibre. -/
def curveLineFibreIso (E : RigidifiedLineBundle c ε (affineBase R R))
    {T : Scheme.{0}} (t : T ⟶ Spec ↧R) :
    (Scheme.Modules.pullback (pullback.fst c t)).obj (curveLine E) ≅
      (E.pullbackAlong (toIntegral t)).L := by
  have h : pullback.fst c t ≫ (integralBaseIso c).hom = baseChangeSnd c (toIntegral t) := by
    apply (cancel_mono (integralBaseIso c).inv).mp
    rw [Category.assoc, (integralBaseIso c).hom_inv_id, Category.comp_id]
    change pullback.fst c t = baseChangeSnd c (toIntegral t) ≫ pullback.fst c (affineBase R R)
    simp only [baseChangeSnd, pullback.map, pullback.lift_fst, Category.comp_id]
  exact (Scheme.Modules.pullbackComp _ _).app E.L ≪≫ (Scheme.Modules.pullbackCongr h).app E.L

theorem curveLine_square (E : RigidifiedLineBundle c ε (affineBase R R))
    (h : Nonempty (E.L ⊗ E.L ≅ 𝟙_ _)) :
    Nonempty (curveLine E ⊗ curveLine E ≅ 𝟙_ _) :=
  ⟨(Scheme.Modules.pullbackTensorObjIso (integralBaseIso c).hom E.L E.L).symm ≪≫
    (Scheme.Modules.pullback (integralBaseIso c).hom).mapIso h.some ≪≫
    Scheme.Modules.pullbackUnitIso _⟩

end OggCES.DyadicPicard

namespace ModularCurve
open OggCES.DyadicPicard
open JZeroNeronObjectAtP
open Polynomial
local notation "R" => JZeroNeronObjectAtP.baseRing 2
local notation "Qbar" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N]
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀
local notation "Xto" => IgusaScheme.igusaTo N 2

/-- The divisor and rational radicand attached to a nonzero point of the
dyadic reduction kernel are realized on the actual integral modular curve.
Its square-trivial line is trivial over the prime field and represents the
very same divisor on the geometric generic fibre. -/
theorem jZero_exists_dyadic_radicand_and_model_line (hN : ¬ 2 ∣ N) (A : ValuationSubring Qbar)
    (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2] (z : JZero N) (hz : z ≠ 0)
    (fixed : ∀ σ : Gal(Qbar/ℚ), σ • z = z)
    (torsion : IsOfFinAddOrder z) (red : reductionModL A N z = 0) :
    ∃ D : Divisor.degZero (K := Qbar) (F := ↥Fbar), Pic0.mk D = z ∧
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val) ∧
      ∃ κ : F₀, κ ≠ 0 ∧ (∀ v : Place Qbar Fbar, v.ord (ι κ) = 2 * D.val v) ∧
        (∀ a : Qbarˣ, Irreducible (Polynomial.X^2 - C (algebraMap Qbar Fbar a.val * ι κ))) ∧
        ∃ M : LevelModel N 2 A, M.toLevelData.IsJacobian ∧ ∃ L : (IgusaScheme N 2).Modules,
          Scheme.Modules.IsInvertible L ∧ Nonempty (L ⊗ L ≅ 𝟙_ _) ∧
          Nonempty ((Scheme.Modules.pullback (pullback.fst Xto (affineBase R (ZMod 2)))).obj L ≅ 𝟙_ _) ∧
          Nonempty ((Scheme.Modules.pullback (pullback.fst Xto (genPt 2))).obj L ≅ M.geometricDivisorLine D.val) ∧
          ¬ Nonempty (M.geometricDivisorLine D.val ≅ 𝟙_ _) := by
  obtain ⟨D, hD, inv, κ, nz, ordκ, irr⟩ := jZero_exists_dyadic_radicand N hN A hA z hz fixed torsion red
  obtain ⟨M,hJ,x,_,hsq,hsp,hη,hnt⟩ := jZero_exists_dyadic_line_bundle_of_divisor N hN A hA D
    (hD ▸ hz) (hD ▸ fixed) (hD ▸ torsion) (hD ▸ red)
  let E := M.rep.poincare.pullbackAlong x.val
  exact ⟨D,hD,inv,κ,nz,ordκ,irr,M,hJ,curveLine E,E.isInvertible.pullback _,curveLine_square E hsq,
    ⟨curveLineFibreIso E _ ≪≫ hsp.some⟩,⟨curveLineFibreIso E _ ≪≫ hη.some⟩,hnt⟩

end ModularCurve
