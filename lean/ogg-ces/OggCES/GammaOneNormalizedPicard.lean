import OggCES.GammaOneIntegralJacobian
import Theorems.Thm_AlgebraicGeometry_RelPicard_exists_pic0_equiv_points_of_representsRelSubPic_of_abelJacobi

/-! # Abel–Jacobi point maps and the Poincaré bundle on the good integral X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve ModularCurve
open AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
local prefix:max "↧" => CommRingCat.of

variable {R : Type} [CommRing R] {X J : Scheme.{0}}
variable {c : X ⟶ Spec ↧R} {f : J ⟶ Spec ↧R}
variable (ε : SchemeHomOver (𝟙 _) c) (L : RelativeGroupLaw R f) (aj : SchemeHomOver c f)
variable {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]

/-- The identification of the Jacobian points with divisor classes, normalized
by the Abel–Jacobi image of each geometric point relative to the marked section. -/
structure AbelJacobiPointMap (t : Spec ↧K ⟶ Spec ↧R) (M : CurveModel K F)
    (e : M.C ⟶ pullback c t) where
  equiv : Pic0 K F ≃ SchemeHomOver t f
  add : ∀ x y, equiv (x+y) = L.mul _ (equiv x) (equiv y)
  difference : ∀ (x s : {q : Spec ↧K ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
    s.1 ≫ e ≫ pullback.fst c t = t ≫ ε.1 →
    ∃ Dv : Divisor.degZero (K:=K) (F:=F),
      Dv.val = Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
      (equiv (Pic0.mk Dv)).1 = x.1 ≫ e ≫ pullback.fst c t ≫ aj.1

/-- The Poincaré line at the Abel–Jacobi point x is the line of the signed
divisor given by x and the chosen section. This describes its actual fibre. -/
def PoincareOnPoints {D : RelativePic0Designation R c}
    (rep : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) (j : SchemeHomOver c D.toBase)
    [IsSeparated c] : Prop :=
  ∀ (k : Type) [Field k] (t : Spec ↧k ⟶ Spec ↧R) (x : SchemeHomOver t c),
    Nonempty ((rep.poincare.pullbackAlong
      ⟨x.1 ≫ j.1,(Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) j.2).trans x.2)⟩).L ≅
      (RelEffCartierDiv.ofPoint c x.1 x.2).lineBundle ⊗
      (RelEffCartierDiv.ofPoint c (t ≫ ε.1)
        ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) ε.2).trans (Category.comp_id t)))).idealModule)

variable (N r : ℕ) [NeZero N] [Fact r.Prime]
local notation "Rloc" => GaloisRep.ratLocalizedAt r
local notation "mcurve" => integralCurveMap N r
local notation "cusp" => integralInfinity N r

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- A single integral Poincaré bundle has normalized Abel–Jacobi maps on
every algebraically closed fibre of the good X₁(N) model. -/
theorem exists_normalized_integral_picard (good : ¬ r ∣ N) :
    letI : IsProper mcurve := (integralCurve_good N r good).1
    ∃ (D : RelativePic0Designation Rloc mcurve)
      (rep : RepresentsRelSubPic mcurve cusp (algEquivZeroCut mcurve cusp) D)
      (j : SchemeHomOver mcurve D.toBase),
      AbelianSchemePropertyBundle Rloc D.toBase ∧
      (rep.relativeGroupLaw (P:=algEquivZeroGroupCut mcurve cusp)).IsCommutative ∧
      PoincareOnPoints cusp rep j ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (i : Rloc →+* k) (E : Type) [Field E]
        [Algebra k E] [IsCurveOver k E] (M : CurveModel k E)
        (e : M.C ⟶ pullback mcurve (Spec.map (CommRingCat.ofHom i))) [IsIso e],
        e ≫ pullback.snd _ _ = M.toBase →
        Nonempty (AbelJacobiPointMap cusp (rep.relativeGroupLaw (P:=algEquivZeroGroupCut mcurve cusp)) j
          (Spec.map (CommRingCat.ofHom i)) M e) := by
  obtain ⟨proper,smooth,geom⟩ := integralCurve_good N r good
  let : IsProper mcurve := proper
  let : SmoothOfRelativeDimension 1 mcurve := smooth
  let : GeometricallyIntegral mcurve := geom
  obtain ⟨D,⟨rep⟩,sD,pD,gD,_⟩ := exists_integral_relative_picard N r good
  obtain ⟨j,zero,lines⟩ := exists_abelJacobi_of_representsRelSubPic Rloc mcurve cusp D rep
  obtain ⟨abelian,points⟩ := exists_pic0_equiv_points_of_representsRelSubPic_of_abelJacobi
    Rloc mcurve cusp D rep sD pD gD j zero lines
  refine ⟨D,rep,j,abelian,rep.relativeGroupLaw_isCommutative (P:=algEquivZeroGroupCut mcurve cusp),lines,?_⟩
  intro k _ _ i E _ _ _ M e _ he
  obtain ⟨pts,addPts,diffs⟩ := points k i E M e he
  exact ⟨⟨pts,addPts,diffs⟩⟩

end OggCES.J1.GoodReduction

