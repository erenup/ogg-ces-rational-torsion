import OggCES.GammaOnePoincareFrameClass
import OggCES.GammaOneDyadicThickening
import OggCES.DyadicModularDivisorModel
import OggCES.DyadicIntegralTwoSection

/-! # Integral Poincaré lines realizing a prescribed divisor class on X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction.DyadicModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve ModularCurve NeronModelInfra
open GoodReductionJacobian AlgebraicGeometry.RelPicard OggCES.DyadicPicard OggCES.DyadicClosure OggCES.J1.Cuspidal
open scoped MonoidalCategory
local prefix:max "↧" => CommRingCat.of
variable (N : ℕ) [NeZero N]
local notation "Rloc" => GaloisRep.ratLocalizedAt 2
local notation "Cbar" => AlgebraicClosure ℚ
local notation "Fbar" => x1FunctionFieldBar N
local notation "Xint" => integralCurve N 2
local notation "c" => integralCurveMap N 2
local notation "ε" => integralInfinity N 2
local notation "t" => JZeroNeronObjectAtP.genPt 2
local notation "t₀" => affineBase Rloc (ZMod 2)
local notation "b" => affineBase Rloc Rloc

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1800000 in
/-- When the integral two-torsion section has the prescribed generic point
and specializes to the identity over the prime field, its Poincaré line
has all the required integral, special and geometric generic fibres. -/
theorem line_of_marked_two_section (good : ¬ 2 ∣ N) (D₀ : GeometricDegreeZero N)
    (J : RelativePic0Designation Rloc c) (rep : RepresentsRelSubPic c ε (algEquivZeroCut c ε) J)
    (j : SchemeHomOver c J.toBase)
    (lines : letI : IsProper c := (integralCurve_good N 2 good).1; PoincareOnPoints ε rep j)
    (M : CurveModel Cbar Fbar) (e : M.C ⟶ pullback c t) [IsIso e] (overM : e ≫ pullback.snd _ _ = M.toBase)
    (pm : AbelJacobiPointMap ε (rep.relativeGroupLaw (P:=algEquivZeroGroupCut c ε)) j t M e)
    (x : (rep.relativeGroupLaw (P:=algEquivZeroGroupCut c ε)).torsionSubset b 2)
    (generic : t ≫ x.val.1 = (pm.equiv (Pic0.mk D₀)).1)
    (special : t₀ ≫ x.val.1 = ((rep.relativeGroupLaw (P:=algEquivZeroGroupCut c ε)).one t₀).1) :
    ∃ L : (Xint).Modules, Scheme.Modules.IsInvertible L ∧ Nonempty (L ⊗ L ≅ 𝟙_ _) ∧
      Nonempty ((Scheme.Modules.pullback (primeProjection N)).obj L ≅ 𝟙_ _) ∧
      ∃ C : M.FrameCoordinates ((Scheme.Modules.pullback (e ≫ pullback.fst c t)).obj L),
        (QuotientAddGroup.mk C.divisor : Pic Cbar Fbar) = QuotientAddGroup.mk D₀.val := by
  obtain ⟨proper,smooth,_⟩ := integralCurve_good N 2 good
  let : IsCurveOver Cbar ↥Fbar := isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 Cbar N
  let P := algEquivZeroGroupCut c ε
  let law := rep.relativeGroupLaw (P:=P)
  let E := rep.poincare.pullbackAlong x.val
  let L := curveLine E
  have invL : Scheme.Modules.IsInvertible L := E.isInvertible.pullback _
  have hs : postComp x.val (toIntegral t₀) = law.one t₀ := Subtype.ext special
  have hg : postComp x.val (toIntegral t) = pm.equiv (Pic0.mk D₀) := Subtype.ext generic
  have sF := rep.poincare.pullbackAlongPullbackAlongIso x.val (toIntegral t₀)
  have gF := rep.poincare.pullbackAlongPullbackAlongIso x.val (toIntegral t)
  rw [hs] at sF
  rw [hg] at gF
  refine ⟨L,invL,curveLine_square E (poincare_square (P:=P) rep b x),
    ⟨curveLineFibreIso E t₀ ≪≫ sF ≪≫ (poincare_unit (P:=P) rep t₀).some⟩,?_⟩
  have gf : (Scheme.Modules.pullback (pullback.fst c t)).obj L ≅ (rep.poincare.pullbackAlong (pm.equiv (Pic0.mk D₀))).L :=
    curveLineFibreIso E t ≪≫ gF
  let B := (Scheme.Modules.pullback (e ≫ pullback.fst c t)).obj L
  have iso : B ≅ (Scheme.Modules.pullback e).obj (rep.poincare.pullbackAlong (pm.equiv (Pic0.mk D₀))).L :=
    ((Scheme.Modules.pullbackComp e (pullback.fst c t)).app L).symm ≪≫ (Scheme.Modules.pullback e).mapIso gf
  exact poincare_frame_class rep t M e overM lines pm D₀ B (invL.pullback _) ⟨iso⟩

end OggCES.J1.GoodReduction.DyadicModel

