import OggCES.CurveLineAtlas
import OggCES.CurveLineIsomorphisms

/-! The Cartier class of an arbitrary locally free rank-one sheaf depends
only on its isomorphism class in the category of sheaves of modules. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable {X : Scheme.{0}} [IsIntegral X] {M P : X.Modules}
namespace RankOneAtlas
variable (L : RankOneAtlas M) (B : RankOneAtlas P)
local notation "η" => genericPoint X

/-- The generic multiplier of a module-sheaf homomorphism between rank-one
objects, expressed in any pair of generic frames. -/
def mapScalar (φ : M ⟶ P) : X.functionField :=
  B.genericValue (L.chart η) (φ.app (L.chart η) (L.basis η (L.chart η) le_rfl 1))

omit [IsIntegral X] in
theorem hom_natural (φ : M ⟶ P) {U V : X.Opens} (j : U ⟶ V) (s : Γ(M,V)) :
    P.presheaf.map j.op (φ.app V s)=φ.app U (M.presheaf.map j.op s) :=
  (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality j.op) s).symm

theorem genericValue_hom (φ : M ⟶ P) (U : X.Opens) [Nonempty U] (s : Γ(M,U)) :
    B.genericValue U (φ.app U s)=L.mapScalar B φ*L.genericValue U s := by
  let W := L.genericOverlap U
  let j : W ⟶ U := homOfLE inf_le_left
  let t : W ⟶ L.chart η := homOfLE inf_le_right
  let r := (L.basis η W inf_le_right).symm (M.presheaf.map j.op s)
  let u := L.basis η (L.chart η) le_rfl 1
  have unit : M.presheaf.map t.op u=L.basis η W inf_le_right 1 := by
    have e := L.naturality η t le_rfl (1:Γ(X,L.chart η))
    rwa [(X.presheaf.map t.op).hom.map_one] at e
  have sr : M.presheaf.map j.op s = r • M.presheaf.map t.op u := by
    rw [unit,←LinearEquiv.map_smul]
    change M.presheaf.map j.op s=L.basis η W _ (r*1)
    rw [mul_one,LinearEquiv.apply_symm_apply]
  change B.genericValue U (φ.app U s)=B.genericValue _ (φ.app _ u)*X.germToFunctionField W r
  calc
    _ = B.genericValue W (P.presheaf.map j.op (φ.app U s)) := (B.genericValue_restrict j _).symm
    _ = X.germToFunctionField W r * B.genericValue W (P.presheaf.map t.op (φ.app _ u)) := by
      rw [hom_natural φ j,sr,Scheme.Modules.Hom.app_smul,←hom_natural φ t,B.genericValue_smul]
    _ = _ := by rw [B.genericValue_restrict,mul_comm]

/-- A sheaf isomorphism is fiberwise multiplication by a unit after any
two local trivializations. In particular its generic multiplier never vanishes. -/
theorem iso_local_unit (e : M ≅ P) (x : X) :
    ∃ c : (X.presheaf.stalk x)ˣ, L.mapScalar B e.hom*L.generatorValue x=
      B.generatorValue x*algebraMap _ X.functionField c.val := by
  let V := L.chart x⊓B.chart x
  let xv : x∈V := ⟨L.mem_chart x,B.mem_chart x⟩
  let _ : Nonempty V := ⟨⟨x,xv⟩⟩
  let lin : Γ(M,V) ≃ₗ[Γ(X,V)] Γ(P,V) := {
    toFun := e.hom.app V
    invFun := e.inv.app V
    left_inv := fun s ↦ by
      change (ConcreteCategory.hom ((e.hom≫e.inv).app V)) s=s
      rw [e.hom_inv_id];rfl
    right_inv := fun s ↦ by
      change (ConcreteCategory.hom ((e.inv≫e.hom).app V)) s=s
      rw [e.inv_hom_id];rfl
    map_add' := (e.hom.app V).hom.map_add
    map_smul' := e.hom.app_smul }
  let a := L.basis x V inf_le_left
  let b := B.basis x V inf_le_right
  let u := coordinateUnit ((a.trans lin).trans b.symm)
  let c := Units.map (X.presheaf.germ V x xv).hom.toMonoidHom u
  refine ⟨c,?_⟩
  have eu : b u.val=e.hom.app V (a 1) := b.apply_symm_apply _
  have g := congrArg (B.genericValue V) eu
  change B.genericValue V (B.basis x V _ u.val)=B.genericValue V (e.hom.app V (L.basis x V _ 1)) at g
  rw [L.genericValue_hom B,B.genericValue_basis,L.genericValue_basis,(X.germToFunctionField V).hom.map_one,mul_one] at g
  exact g.symm.trans (congrArg (B.generatorValue x * ·) (X.algebraMap_germ_eq_germToFunctionField xv u.val).symm)

theorem class_invariant (e : M ≅ P) : L.frames.classOf=B.frames.classOf := by
  have ne : L.mapScalar B e.hom≠0 := by
    obtain ⟨c,h⟩ := L.iso_local_unit B e η
    rw [L.generatorValue_generic,B.generatorValue_generic,mul_one,one_mul] at h
    rw [h]
    exact (c.isUnit.map (@algebraMap (X.presheaf.stalk η) X.functionField _ _ (stalkFunctionFieldAlgebra X η))).ne_zero
  let a := Units.mk0 _ ne
  apply (L.frames.class_eq_iff_multiplier B.frames).mpr
  refine ⟨a,fun x ↦ ?_⟩
  obtain ⟨c,h⟩ := L.iso_local_unit B e x
  refine ⟨c,Units.ext ?_⟩
  change algebraMap _ X.functionField c.val=(a*L.frames.rationalFrame x/B.frames.rationalFrame x).val
  rw [Units.val_div_eq_div_val,Units.val_mul,L.frameValue,B.frameValue]
  apply (eq_div_iff (B.generatorValue_ne_zero x)).mpr
  exact (mul_comm _ _).trans h.symm

end RankOneAtlas

namespace LineFrames
variable (A : LineFrames X)

theorem self_transition (i : X) : (A.transition i i).val=1 := by rw [A.transition_ratio,div_self']

theorem moduleAtlas_genericValue (U : X.Opens) [Nonempty U]
    (s : Γ(A.lineSheaf,U)) (x : U) : A.moduleAtlas.genericValue U s = (s : A.sections U).val x := by
  let W := A.moduleAtlas.genericOverlap U
  let j : W ⟶ U := homOfLE inf_le_left
  let r := (A.localFrame (genericPoint X) (inf_le_right : W≤A.chart _)).symm (A.lineSheaf.presheaf.map j.op s)
  let y : W := ⟨genericPoint X,RankOneAtlas.generic_mem,A.chart_generic _⟩
  have e := congrArg (fun z : A.sections W ↦ z.val y)
    ((A.localFrame (genericPoint X) (inf_le_right : W≤A.chart _)).apply_symm_apply (A.lineSheaf.presheaf.map j.op s))
  change (A.rationalFrame (genericPoint X)).val*evalAt W y r=(s : A.sections U).val (j y) at e
  have unit : A.rationalFrame (genericPoint X)=1 := A.self_transition _
  rw [unit,Units.val_one,one_mul] at e
  change X.germToFunctionField W r=_
  exact (X.algebraMap_germ_eq_germToFunctionField y.property r).symm.trans (e.trans ((s:A.sections U).property.1 (j y) x))

theorem moduleAtlas_frame (i : X) :
    A.moduleAtlas.generatorValue i=(A.rationalFrame i).val := by
  let x : A.chart i := ⟨i,A.mem_chart i⟩
  let _ : Nonempty (A.chart i) := ⟨x⟩
  have e := A.moduleAtlas_genericValue (A.chart i) (A.localFrame i le_rfl 1) x
  change A.moduleAtlas.generatorValue i=(A.rationalFrame i).val*evalAt (A.chart i) x 1 at e
  rwa [(evalAt _ _).map_one,mul_one] at e

theorem moduleAtlas_class : A.moduleAtlas.frames.classOf=A.classOf := by
  have eqn : A.moduleAtlas.frames.divisor=A.divisor := by
    apply Subtype.ext
    funext x
    exact congrArg (equation X x) (Units.ext ((A.moduleAtlas.frameValue x).trans (A.moduleAtlas_frame x)))
  exact congrArg (QuotientGroup.mk' (principalCartier X).range) eqn

theorem nonempty_iso_iff_class_eq (B : LineFrames X) :
    Nonempty (A.lineSheaf ≅ B.lineSheaf) ↔ A.classOf=B.classOf := by
  refine ⟨fun ⟨e⟩ ↦ ?_,A.nonempty_iso_of_class_eq B⟩
  exact A.moduleAtlas_class.symm.trans ((A.moduleAtlas.class_invariant B.moduleAtlas e).trans B.moduleAtlas_class)

end LineFrames
end OggCES.J0.CurveCartier
