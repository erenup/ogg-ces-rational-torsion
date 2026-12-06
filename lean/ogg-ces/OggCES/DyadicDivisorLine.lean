import OggCES.DyadicDivisorSupport
import OggCES.DyadicPoincare
import Theorems.Thm_ModularCurve_JZeroNeronObjectAtP_LevelModel_nonempty_poincare_pullbackAlong_pts_pic0Mk_iso_pointTwist

/-! # The divisor represented by the integral dyadic Poincaré bundle -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicCurve NeronModelInfra GoodReductionJacobian IsLocalRing OggCES.DyadicClosure
open scoped MonoidalCategory

namespace ModularCurve.JZeroNeronObjectAtP.LevelModel
open OggCES.DyadicPicard
variable {N p : ℕ} [NeZero N] [Fact p.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}

local notation "Xto" => IgusaScheme.igusaTo N p
local notation "Fbar" => (modularFunctionFieldBar N)

/-- The geometric point of the integral modular curve at the place w. -/
def pointOverPlace (M : LevelModel N p A) (w : Place (AlgebraicClosure ℚ) Fbar) :
    SchemeHomOver (genPt p) Xto := by
  let q := M.Meta₀.pointEquivPlace.symm w
  refine ⟨q.1 ≫ M.eeta₀ ≫ pullback.fst Xto (genPt p), ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc M.eeta₀, M.heeta₀,
    ← Category.assoc, q.2, Category.id_comp]

/-- The geometric divisor line bundle, formed from the actual point ideals.
Positive coefficients contribute O(P) and negative ones contribute O(-P). -/
def geometricDivisorLine (M : LevelModel N p A) (d : Divisor (AlgebraicClosure ℚ) Fbar) :
    (pullback Xto (genPt p)).Modules :=
  have : IsProper Xto := M.proper₀
  (List.finRange (Fintype.card d.support)).foldr (fun i L ↦
    let v := placeAt d i
    let x := M.pointOverPlace v
    let I := (RelEffCartierDiv.ofPoint Xto x.val x.property).I
    (I ^ (d v).toNat).invModule ⊗ (I ^ (-(d v)).toNat).module ⊗ L) (𝟙_ _)

set_option backward.isDefEq.respectTransparency.types false in
/-- Every degree-zero divisor on the actual geometric modular curve gives
the indicated Poincaré fibre, with the points and multiplicities recovered
from the divisor itself. -/
theorem poincare_fibre_iso_geometricDivisorLine [NeZero p] (M : LevelModel N p A)
    (hJ : M.toLevelData.IsJacobian) (D : Divisor.degZero (K := AlgebraicClosure ℚ) (F := Fbar)) :
    Nonempty ((M.rep.poincare.pullbackAlong (M.pts (Pic0.mk D))).L ≅ M.geometricDivisorLine D.val) := by
  have : IsProper Xto := M.proper₀
  let d := D.val
  let q i := M.Meta₀.pointEquivPlace.symm (placeAt d i)
  let x i := M.pointOverPlace (placeAt d i)
  let pos i := (d (placeAt d i)).toNat
  let neg i := (-(d (placeAt d i))).toNat
  apply nonempty_poincare_pullbackAlong_pts_pic0Mk_iso_pointTwist N p A M hJ q x
    (fun _ ↦ rfl) pos neg (signed_support_degree_zero N D) D
  simpa only [q, Equiv.apply_symm_apply] using signed_support_sum d

set_option backward.isDefEq.respectTransparency.types false in
/-- For an integral section representing the class of D, the geometric
restriction of its integral line is O(D). -/
theorem integral_poincare_fibre_iso_geometricDivisorLine [NeZero p] (M : LevelModel N p A)
    (hJ : M.toLevelData.IsJacobian)
    (x : SchemeHomOver (affineBase (baseRing p) (baseRing p)) M.D₀.toBase)
    (D : Divisor.degZero (K := AlgebraicClosure ℚ) (F := Fbar))
    (hx : genPt p ≫ x.val = (M.pts (Pic0.mk D)).val) :
    Nonempty (((M.rep.poincare.pullbackAlong x).pullbackAlong (toIntegral (genPt p))).L ≅
      M.geometricDivisorLine D.val) := by
  have h : postComp x (toIntegral (genPt p)) = M.pts (Pic0.mk D) := Subtype.ext hx
  have e := M.rep.poincare.pullbackAlongPullbackAlongIso x (toIntegral (genPt p))
  rw [h] at e
  exact ⟨e ≪≫ (M.poincare_fibre_iso_geometricDivisorLine hJ D).some⟩

end ModularCurve.JZeroNeronObjectAtP.LevelModel

namespace ModularCurve
open JZeroNeronObjectAtP OggCES.DyadicPicard

/-- For a rational torsion divisor class reducing to zero at two, an integral
square-trivial line trivial on the special fibre has geometric generic fibre
the explicit divisor line of the given representative. -/
theorem jZero_exists_dyadic_line_bundle_of_divisor (N : ℕ) [NeZero N] (hN : ¬ 2 ∣ N)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2]
    (D : Divisor.degZero (K := AlgebraicClosure ℚ) (F := ↥(modularFunctionFieldBar N)))
    (nonzero : Pic0.mk D ≠ 0) (fixed : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • Pic0.mk D = Pic0.mk D)
    (torsion : IsOfFinAddOrder (Pic0.mk D)) (red : reductionModL A N (Pic0.mk D) = 0) :
    ∃ M : LevelModel N 2 A, M.toLevelData.IsJacobian ∧
      ∃ x : M.law.torsionSubset (affineBase (baseRing 2) (baseRing 2)) 2,
        genPt 2 ≫ x.val.1 = (M.pts (Pic0.mk D)).1 ∧
        let E := M.rep.poincare.pullbackAlong x.val
        Nonempty (E.L ⊗ E.L ≅ 𝟙_ _) ∧
        Nonempty ((E.pullbackAlong (toIntegral (affineBase (baseRing 2) (ZMod 2)))).L ≅ 𝟙_ _) ∧
        Nonempty ((E.pullbackAlong (toIntegral (genPt 2))).L ≅ M.geometricDivisorLine D.val) ∧
        ¬ Nonempty (M.geometricDivisorLine D.val ≅ 𝟙_ _) := by
  obtain ⟨M,hJ,x,hx,hsq,hsp,hnt⟩ := jZero_exists_dyadic_line_bundle N hN A hA (Pic0.mk D) nonzero fixed torsion red
  obtain ⟨e⟩ := M.integral_poincare_fibre_iso_geometricDivisorLine hJ x.val D hx
  exact ⟨M,hJ,x,hx,hsq,hsp,⟨e⟩,fun ⟨a⟩ ↦ hnt ⟨e ≪≫ a⟩⟩

end ModularCurve

