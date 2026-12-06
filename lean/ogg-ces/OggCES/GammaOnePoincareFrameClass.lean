import OggCES.GammaOneFibrePointDivisors
import OggCES.GammaOneModelSpecialization
import OggCES.DyadicPoincare

/-! # The divisor class of the normalized Poincaré line on each geometric fibre -/

noncomputable section
namespace OggCES.J1.GoodReduction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry.RelPicard OggCES.DyadicPicard
open P2MW.S_ModularCurve_exists_pts_heckeRingAction_relJacobian_jZero_of_representsRelSubPic_of_ratCurveModel_of_abelJacobi.B2Glue
open MonoidalCategory
local prefix:max "↧" => CommRingCat.of
variable {R K F : Type} [CommRing R] [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
variable {X : Scheme.{0}} {c : X ⟶ Spec ↧R} [IsProper c] [SmoothOfRelativeDimension 1 c]
variable {ε : SchemeHomOver (𝟙 _) c} {D : RelativePic0Designation R c}
variable (rep : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) {j : SchemeHomOver c D.toBase}
variable (t : Spec ↧K ⟶ Spec ↧R) (M : CurveModel K F) (e : M.C ⟶ pullback c t) [IsIso e]
local notation "gLaw" => rep.relativeGroupLaw (P:=algEquivZeroGroupCut c ε)
local notation "Point" => {q : Spec ↧K ⟶ M.C // q ≫ M.toBase = 𝟙 _}

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2200000 in
/-- On a fibre normalized by the marked section, the Poincaré line of every
divisor class has meromorphic coordinates representing exactly that class. -/
theorem poincare_frame_class (overM : e ≫ pullback.snd _ _ = M.toBase)
    (lines : PoincareOnPoints ε rep j) (pm : AbelJacobiPointMap ε gLaw j t M e)
    (D₀ : Divisor.degZero (K:=K) (F:=F)) (B : M.C.Modules) (lineB : Scheme.Modules.IsInvertible B)
    (repB : Nonempty (B ≅ (Scheme.Modules.pullback e).obj (rep.poincare.pullbackAlong (pm.equiv (Pic0.mk D₀))).L)) :
    ∃ C : M.FrameCoordinates B,
      (QuotientAddGroup.mk C.divisor : Pic K F) = QuotientAddGroup.mk D₀.val := by
  classical
  obtain ⟨cl,iso,tensor,_,points,frames⟩ := M.exists_classMap_frameCoordinates
  let A (x : Pic0 K F) := rep.poincare.pullbackAlong (pm.equiv x)
  let T (x : Pic0 K F) := (Scheme.Modules.pullback e).obj (A x).L
  have invT (x : Pic0 K F) : Scheme.Modules.IsInvertible (T x) := (A x).isInvertible.pullback e
  let eval (x : Pic0 K F) := cl (T x)
  have add (x y : Pic0 K F) : eval (x+y) = eval x + eval y := by
    have he : Nonempty ((A (x+y)).L ≅ (A x).L ⊗ (A y).L) := by
      change Nonempty ((rep.poincare.pullbackAlong (pm.equiv (x+y))).L ≅ _)
      rw [pm.add]
      exact rep.nonempty_poincare_pullbackAlong_mul_iso (P:=algEquivZeroGroupCut c ε)
        (T:=Over.mk t) (schemeHomOverToOverHom (pm.equiv x)) (schemeHomOverToOverHom (pm.equiv y))
    exact (iso _ _ (invT _) ⟨(Scheme.Modules.pullback e).mapIso he.some ≪≫
      Scheme.Modules.pullbackTensorObjIso e _ _⟩).trans (tensor _ _ (invT _) (invT _))
  let ψ : Pic0 K F →+ Pic K F := AddMonoidHom.mk' eval add
  let forget : Pic0 K F →+ Pic K F :=
    QuotientAddGroup.map _ _ (Divisor.degZero (K:=K) (F:=F)).subtype (fun _ h ↦ h)
  let s := markedFibrePoint M e overM ε
  have hs := markedFibrePoint_value M e overM ε
  choose Δ diff point using fun x : Point ↦ pm.difference x s hs
  let q (w : Place K F) := M.pointEquivPlace.symm w
  have difference (w : Place K F) : (Δ (q w)).val = Finsupp.single w 1 - Finsupp.single (M.pointEquivPlace s) 1 := by
    rw [diff,M.pointEquivPlace.apply_symm_apply]
  have agree : ψ = forget := by
    apply AddMonoidHom.eq_of_eqOn_dense (pic0_closure_eq_top (M.pointEquivPlace s) (fun w ↦ Δ (q w)) difference)
    rintro _ ⟨w,rfl⟩
    let x := q w
    let z := familyPoint M e overM x
    let s₀ : SchemeHomOver t c := ⟨t ≫ ε.1,by rw [Category.assoc,ε.2,Category.comp_id]⟩
    have baseEq : s₀ = familyPoint M e overM s := Subtype.ext hs.symm
    let plus (y : SchemeHomOver t c) := (RelEffCartierDiv.ofPoint c y.1 y.2).lineBundle
    let minus (y : SchemeHomOver t c) := (RelEffCartierDiv.ofPoint c y.1 y.2).idealModule
    have marked : pm.equiv (Pic0.mk (Δ x)) = ⟨z.1 ≫ j.1,by rw [Category.assoc,j.2,z.2]⟩ := by
      apply Subtype.ext
      simpa only [z,familyPoint,Category.assoc] using point x
    have lineIso : Nonempty ((A (Pic0.mk (Δ x))).L ≅ plus z ⊗ minus (familyPoint M e overM s)) := by
      change Nonempty ((rep.poincare.pullbackAlong (pm.equiv _)).L ≅ _)
      rw [marked,← baseEq]
      exact lines K t z
    have prod : Nonempty (T (Pic0.mk (Δ x)) ≅ x.1.ker.invModule ⊗ s.1.ker.module) :=
      ⟨(Scheme.Modules.pullback e).mapIso lineIso.some ≪≫ Scheme.Modules.pullbackTensorObjIso e _ _ ≪≫
        tensorIso (pullback_point_ideal_lines M e overM x).1.some (pullback_point_ideal_lines M e overM s).2.some⟩
    have plusClass := (points x 1).1
    have minusClass := (points s 1).2
    simp only [pow_one,one_nsmul] at plusClass minusClass
    change cl (T (Pic0.mk (Δ x))) = QuotientAddGroup.mk (Δ x).val
    rw [iso _ _ (invT _) prod,tensor _ _
      (Scheme.Hom.isInvertible_ker_of_comp_eq_id (p:=M.toBase) x.1 x.2).isInvertible_invModule
      (Scheme.Hom.isInvertible_ker_of_comp_eq_id (p:=M.toBase) s.1 s.2).isInvertible_module,
      plusClass,minusClass,diff]
    change _ = (QuotientAddGroup.mk' _) (_-_)
    change (QuotientAddGroup.mk' _) _ + (QuotientAddGroup.mk' _) (-_) = (QuotientAddGroup.mk' _) (_-_)
    rw [map_sub,map_neg,sub_eq_add_neg]
  obtain ⟨C,hC⟩ := frames B lineB
  exact ⟨C,hC.symm.trans ((iso B (T _) lineB repB).trans (DFunLike.congr_fun agree (Pic0.mk D₀)))⟩

end OggCES.J1.GoodReduction

