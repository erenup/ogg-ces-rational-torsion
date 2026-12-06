import OggCES.GammaOneNormalizedPicard
import OggCES.LineDivisorCoordinates
import Theorems.Thm_AlgebraicGeometry_Scheme_Hom_nonempty_pullback_ker_pow_invModule_iso_of_isIso

/-! # Point divisors under the Abel–Jacobi marking of a geometric fibre -/

noncomputable section
namespace OggCES.J1.GoodReduction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve NeronModelInfra
open GoodReductionJacobian AlgebraicGeometry.RelPicard
open scoped MonoidalCategory
local prefix:max "↧" => CommRingCat.of
variable {R K F : Type} [CommRing R] [Field K] [Field F] [Algebra K F]
variable {X : Scheme.{0}} {c : X ⟶ Spec ↧R} {t : Spec ↧K ⟶ Spec ↧R}
variable (M : CurveModel K F) (e : M.C ⟶ pullback c t) (overM : e ≫ pullback.snd _ _ = M.toBase)
local notation "GeomPts" => {q : Spec ↧K ⟶ M.C // q ≫ M.toBase = 𝟙 _}

/-- View a geometric fibre point as a point in the family. -/
def familyPoint (x : GeomPts) : SchemeHomOver t c :=
  ⟨x.1 ≫ e ≫ pullback.fst c t,by
    rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc e,overM,← Category.assoc,x.2,Category.id_comp]⟩

/-- The graph of that point in the base change is its original image. -/
theorem familyPoint_graph (x : GeomPts) :
    graphOver c (familyPoint M e overM x).1 (familyPoint M e overM x).2 = x.1 ≫ e := by
  apply pullback.hom_ext
  · rw [graphOver_fst,Category.assoc]; rfl
  · rw [graphOver_snd,Category.assoc,overM,x.2]

/-- The chosen integral base point lifts to the indicated fibre with this marking. -/
def markedFibrePoint [IsIso e] (ε : SchemeHomOver (𝟙 _) c) : GeomPts :=
  ⟨pullback.lift (t ≫ ε.1) (𝟙 _) (by rw [Category.assoc,ε.2,Category.comp_id,Category.id_comp]) ≫ inv e,
    by rw [Category.assoc,← overM,IsIso.inv_hom_id_assoc,pullback.lift_snd]⟩

theorem markedFibrePoint_value [IsIso e] (ε : SchemeHomOver (𝟙 _) c) :
    (markedFibrePoint M e overM ε).1 ≫ e ≫ pullback.fst c t = t ≫ ε.1 := by
  simp only [markedFibrePoint,Category.assoc,IsIso.inv_hom_id_assoc,pullback.lift_fst]

set_option backward.isDefEq.respectTransparency.types false in
/-- Pulling the two signs of a relative point divisor back along the
fibre isomorphism gives the point ideal and its inverse on the marked curve. -/
theorem pullback_point_ideal_lines [IsProper c] [SmoothOfRelativeDimension 1 c] [IsIso e] (x : GeomPts) :
    let z := familyPoint M e overM x
    Nonempty ((Scheme.Modules.pullback e).obj (RelEffCartierDiv.ofPoint c z.1 z.2).lineBundle ≅ x.1.ker.invModule) ∧
    Nonempty ((Scheme.Modules.pullback e).obj (RelEffCartierDiv.ofPoint c z.1 z.2).idealModule ≅ x.1.ker.module) := by
  let z := familyPoint M e overM x
  let g := graphOver c z.1 z.2
  have hx := Scheme.Hom.isInvertible_ker_of_comp_eq_id (p:=M.toBase) x.1 x.2
  have hg : g.ker.IsInvertible := RelEffCartierDiv.isInvertible_I (RelEffCartierDiv.ofPoint c z.1 z.2)
  have both := Scheme.Hom.nonempty_pullback_ker_pow_invModule_iso_of_isIso e g x.1
    (familyPoint_graph M e overM x).symm hg hx 1
  change Nonempty ((Scheme.Modules.pullback e).obj g.ker.invModule ≅ x.1.ker.invModule) ∧
    Nonempty ((Scheme.Modules.pullback e).obj g.ker.module ≅ x.1.ker.module)
  simpa only [pow_one] using both

end OggCES.J1.GoodReduction

