import OggCES.DyadicModularDivisorModel
import Definitions.Def_AlgebraicCurve_CurveModelTransport
import Theorems.Thm_AlgebraicCurve_CurveModel_exists_divisorClassMap
import Theorems.Thm_ModularCurve_isCurveOver_modularFunctionFieldBar

/-! # The class of the point-ideal line on the actual geometric modular fibre -/

noncomputable section
open AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicCurve CategoryTheory CategoryTheory.Limits
open OggCES.DyadicPicard
open scoped MonoidalCategory
namespace ModularCurve.JZeroNeronObjectAtP.LevelModel
variable {N p : ℕ} [NeZero N] [Fact p.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}
local notation "Qbar" => AlgebraicClosure ℚ
local notation "Fbar" => modularFunctionFieldBar N
local notation "Xto" => IgusaScheme.igusaTo N p

/-- The place model transported to the geometric generic fibre itself. -/
def geometricFibreModel (M : LevelModel N p A) : CurveModel Qbar Fbar :=
  M.Meta₀.transport (pullback.snd Xto (genPt p)) (asIso M.eeta₀) M.heeta₀

/-- The point belonging to a specified geometric place on the base-changed curve. -/
def geometricFibrePoint (M : LevelModel N p A) (v : Place Qbar Fbar) :
    {q : Spec (CommRingCat.of Qbar) ⟶ M.geometricFibreModel.C // q ≫ M.geometricFibreModel.toBase = 𝟙 _} :=
  let x := M.Meta₀.pointEquivPlace.symm v
  ⟨x.val ≫ M.eeta₀, by
    change (x.val ≫ M.eeta₀) ≫ pullback.snd Xto (genPt p) = _
    rw [Category.assoc,M.heeta₀,x.property]⟩

theorem geometricFibrePoint_place (M : LevelModel N p A) (v : Place Qbar Fbar) :
    M.geometricFibreModel.pointEquivPlace (M.geometricFibrePoint v) = v := by
  refine (M.Meta₀.transport_pointEquivPlace _ (asIso M.eeta₀) M.heeta₀ (M.geometricFibrePoint v)).trans ?_
  refine (congrArg M.Meta₀.pointEquivPlace ?_).trans (M.Meta₀.pointEquivPlace.apply_symm_apply v)
  apply Subtype.ext
  change ((M.Meta₀.pointEquivPlace.symm v).val ≫ M.eeta₀) ≫ inv M.eeta₀ = _
  rw [Category.assoc,IsIso.hom_inv_id,Category.comp_id]

theorem graph_pointOverPlace (M : LevelModel N p A) (v : Place Qbar Fbar) :
    graphOver Xto (M.pointOverPlace v).val (M.pointOverPlace v).property = (M.geometricFibrePoint v).val := by
  apply pullback.hom_ext
  · rw [graphOver_fst]
    exact (Category.assoc _ _ _).symm
  · rw [graphOver_snd]
    exact (M.geometricFibrePoint v).property.symm

set_option backward.isDefEq.respectTransparency.types false in
/-- A class map additive on tensor products and normalized at the actual
point ideals computes the class of every signed geometric divisor line. -/
theorem classMap_geometricDivisorLine (M : LevelModel N p A)
    (cl : M.geometricFibreModel.C.Modules → Pic Qbar Fbar)
    (tensor : ∀ L L', Scheme.Modules.IsInvertible L → Scheme.Modules.IsInvertible L' →
      cl (L ⊗ L') = cl L + cl L') (unit : cl (𝟙_ _) = 0)
    (points : ∀ (P : {q : Spec (CommRingCat.of Qbar) ⟶ M.geometricFibreModel.C //
                    q ≫ M.geometricFibreModel.toBase = 𝟙 _}) (n : ℕ),
      cl ((P.val.ker ^ n).invModule) = QuotientAddGroup.mk (n • Finsupp.single (M.geometricFibreModel.pointEquivPlace P) (1:ℤ)) ∧
      cl ((P.val.ker ^ n).module) = QuotientAddGroup.mk (-(n • Finsupp.single (M.geometricFibreModel.pointEquivPlace P) (1:ℤ))))
    (d : Divisor Qbar Fbar) : Scheme.Modules.IsInvertible (M.geometricDivisorLine d) ∧
      cl (M.geometricDivisorLine d) = QuotientAddGroup.mk d := by
  classical
  have proper : IsProper Xto := M.proper₀
  let T := Fin (Fintype.card d.support)
  let v (i : T) := placeAt d i
  let P (i : T) := M.geometricFibrePoint (v i)
  let plus (i : T) := ((P i).val.ker ^ (d (v i)).toNat).invModule
  let minus (i : T) := ((P i).val.ker ^ (-(d (v i))).toNat).module
  let step (i : T) (L : M.geometricFibreModel.C.Modules) := plus i ⊗ minus i ⊗ L
  let w (i : T) := Finsupp.single (v i) (((d (v i)).toNat : ℤ) - (-(d (v i))).toNat)
  let q := QuotientAddGroup.mk' (Divisor.principal (K := Qbar) (F := ↥Fbar))
  have singleton (v' : Place Qbar Fbar) (n : ℕ) :
      n • Finsupp.single v' (1:ℤ) = Finsupp.single v' (n:ℤ) := by
    simpa only [Finsupp.singleAddHom_apply,nsmul_eq_mul,mul_one] using ((Finsupp.singleAddHom v').map_nsmul n (1:ℤ)).symm
  have fold (l : List T) : Scheme.Modules.IsInvertible (l.foldr step (𝟙_ _)) ∧
      cl (l.foldr step (𝟙_ _)) = q ((l.map w).sum) := by
    induction l with
    | nil => exact ⟨Scheme.Modules.isInvertible_unit _,unit.trans (map_zero q).symm⟩
    | cons i rest ih =>
      have hI := Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := M.geometricFibreModel.toBase) (P i).val (P i).property
      have hp : Scheme.Modules.IsInvertible (plus i) := (hI.pow _).isInvertible_invModule
      have hm : Scheme.Modules.IsInvertible (minus i) := (hI.pow _).isInvertible_module
      refine ⟨hp.tensor (hm.tensor ih.1),?_⟩
      change cl (plus i ⊗ minus i ⊗ rest.foldr step (𝟙_ _)) = q (w i + (rest.map w).sum)
      rw [tensor _ _ hp (hm.tensor ih.1),tensor _ _ hm ih.1,ih.2,map_add]
      have pos : cl (plus i) = q (Finsupp.single (v i) ((d (v i)).toNat : ℤ)) := by
        simpa only [plus,P,q,QuotientAddGroup.mk'_apply,singleton,geometricFibrePoint_place] using
          (points (P i) (d (v i)).toNat).1
      have neg : cl (minus i) = -q (Finsupp.single (v i) ((-(d (v i))).toNat : ℤ)) := by
        rw [←map_neg]
        simpa only [minus,P,q,QuotientAddGroup.mk'_apply,singleton,geometricFibrePoint_place] using
          (points (P i) (-(d (v i))).toNat).2
      rw [pos,neg]
      dsimp only [w]
      rw [Finsupp.single_sub,map_sub]
      abel
  have eqLine : M.geometricDivisorLine d = (List.finRange (Fintype.card d.support)).foldr step (𝟙_ _) := by
    simp only [geometricDivisorLine,RelEffCartierDiv.ofPoint_I,graph_pointOverPlace]
    rfl
  rw [eqLine]
  have all := fold (List.finRange (Fintype.card d.support))
  refine ⟨all.1,all.2.trans ?_⟩
  rw [← List.ofFn_eq_map,List.sum_ofFn]
  exact congrArg q (signed_support_sum d).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- One isomorphism-invariant class map sends every geometric divisor
line on the integral model's geometric fibre to the class of the very
same divisor, with both positive and negative multiplicities allowed. -/
theorem exists_classMap_geometricDivisorLine (M : LevelModel N p A) :
    ∃ cl : (pullback Xto (genPt p)).Modules → Pic Qbar Fbar,
      (∀ L L', Scheme.Modules.IsInvertible L → Nonempty (L ≅ L') → cl L = cl L') ∧
      ∀ d : Divisor Qbar Fbar, Scheme.Modules.IsInvertible (M.geometricDivisorLine d) ∧
        cl (M.geometricDivisorLine d) = QuotientAddGroup.mk d := by
  have := isCurveOver_modularFunctionFieldBar N
  obtain ⟨cl,eqIso,tensor,unit,points,_⟩ := M.geometricFibreModel.exists_divisorClassMap
  exact ⟨cl,eqIso,M.classMap_geometricDivisorLine cl tensor unit points⟩

/-- Isomorphic point-ideal lines on the actual geometric fibre give equal
classes in the divisor-quotient Jacobian, including for arbitrary signed
degree-zero divisors. -/
theorem pic0_eq_of_geometricDivisorLine_iso (M : LevelModel N p A)
    (D E : Divisor.degZero (K := Qbar) (F := ↥Fbar))
    (iso : Nonempty (M.geometricDivisorLine D.val ≅ M.geometricDivisorLine E.val)) :
    Pic0.mk D = Pic0.mk E := by
  obtain ⟨cl,eqIso,divisor⟩ := M.exists_classMap_geometricDivisorLine
  have h : (QuotientAddGroup.mk D.val : Pic Qbar Fbar) = QuotientAddGroup.mk E.val :=
    (divisor D.val).2.symm.trans ((eqIso _ _ (divisor D.val).1 iso).trans (divisor E.val).2)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change D.val - E.val ∈ Divisor.principal (K := Qbar) (F := ↥Fbar)
  exact QuotientAddGroup.eq_iff_sub_mem.mp h

end ModularCurve.JZeroNeronObjectAtP.LevelModel
