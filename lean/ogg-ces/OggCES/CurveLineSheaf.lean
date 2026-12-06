import OggCES.CurveCechPicard
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The rank-one module sheaf of a line bundle atlas on an integral scheme. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier.LineFrames
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable {X : Scheme.{0}} [IsIntegral X] (A : LineFrames X)

def evalAt (U : X.Opens) (x : U) : Γ(X,U) →+* X.functionField :=
  (algebraMap (X.presheaf.stalk x.val) X.functionField).comp (X.presheaf.germ U x.val x.property).hom

theorem eval_constant (U : X.Opens) (s : Γ(X,U)) (x y : U) :
    evalAt U x s=evalAt U y s := by
  let _ : Nonempty U := ⟨x⟩
  exact (X.algebraMap_germ_eq_germToFunctionField x.property s).trans
    (X.algebraMap_germ_eq_germToFunctionField y.property s).symm

def evalMap (U : X.Opens) : Γ(X,U) →+* (U → X.functionField) := RingHom.pi (evalAt U)

noncomputable abbrev fractionModule (U : X.Opens) :
    Module Γ(X,U) (U → X.functionField) := Module.compHom _ (evalMap U)

attribute [local instance] fractionModule

/-- Modules of regular sections in a rational frame, including the
empty-open convention automatically. -/
def sections (U : X.Opens) : @Submodule Γ(X,U) (U → X.functionField) _ _ (fractionModule U) where
  carrier := {f | (∀ x y, f x=f y) ∧ ∀ x, ∃ b : X.presheaf.stalk x.val,
    f x=(A.rationalFrame x.val).val*algebraMap _ X.functionField b}
  zero_mem' := ⟨fun _ _ ↦ rfl,fun x ↦ ⟨0,by simp⟩⟩
  add_mem' {f g} hf hg := by
    refine ⟨fun x y ↦ congrArg₂ (·+·) (hf.1 x y) (hg.1 x y),fun x ↦ ?_⟩
    obtain ⟨b,hb⟩ := hf.2 x
    obtain ⟨c,hc⟩ := hg.2 x
    exact ⟨b+c,by change f x+g x=_;rw [hb,hc,map_add,mul_add]⟩
  smul_mem' s f hf := by
    refine ⟨fun x y ↦ congrArg₂ (·*·) (eval_constant U s x y) (hf.1 x y),fun x ↦ ?_⟩
    obtain ⟨b,hb⟩ := hf.2 x
    refine ⟨(X.presheaf.germ U x x.property s)*b,?_⟩
    change evalAt U x s*f x=_
    rw [hb,map_mul,mul_left_comm]
    rfl

def predicate : LocalPredicate (X:=X.toTopCat) (fun _ ↦ X.functionField) where
  pred {U} f := f∈A.sections U
  res {U V} i f hf := ⟨fun x y ↦ hf.1 (i x) (i y),fun x ↦ hf.2 (i x)⟩
  locality {U} f h := by
    choose V xV i hv using h
    refine ⟨fun x y ↦ ?_,fun x ↦ (hv x).2 ⟨x.val,xV x⟩⟩
    have g (x : U) : genericPoint X∈V x :=
      ((genericPoint_spec X).mem_open_set_iff (V x).isOpen).mpr ⟨x.val,trivial,xV x⟩
    exact ((hv x).1 ⟨x.val,xV x⟩ ⟨_,g x⟩).trans ((hv y).1 ⟨_,g y⟩ ⟨y.val,xV y⟩)

def restrictSection {U V : X.Opens} (i : U ⟶ V) (f : A.sections V) : A.sections U :=
  ⟨fun x ↦ f.val (i x),(predicate A).res i _ f.property⟩

def additivePresheaf : TopCat.Presheaf Ab X where
  obj U := AddCommGrpCat.of (A.sections U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := restrictSection A i.unop
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable abbrev objectModule (U : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) ((additivePresheaf A).obj U) :=
  inferInstanceAs (Module Γ(X,U.unop) (A.sections U.unop))

def modulePresheaf : X.PresheafOfModules :=
  let _ := objectModule A
  PresheafOfModules.ofPresheaf (additivePresheaf A) (by
  intro U V i s f
  apply Subtype.ext
  funext x
  change evalAt U.unop (i.unop x) s*f.val (i.unop x)=
    evalAt V.unop x (X.presheaf.map i s)*f.val (i.unop x)
  congr 1
  exact congrArg (algebraMap (X.presheaf.stalk x.val) X.functionField)
    (X.presheaf.germ_res_apply i.unop x.val x.property s).symm)

/-- An actual object of mathlib's category of sheaves of modules on the
scheme, glued from the regular sections of the rational local frames. -/
def lineSheaf : X.Modules where
  val := modulePresheaf A
  isSheaf := by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab)).mpr
    exact TopCat.subpresheafToTypes.isSheaf (predicate A)


theorem frame_factor {i y : X} (hy : y∈A.chart i) :
    ∃ c : (X.presheaf.stalk y)ˣ, (A.rationalFrame i).val=
      (A.rationalFrame y).val*algebraMap _ X.functionField c.val := by
  obtain ⟨c,hc⟩ := (A.transition i y).property y ⟨hy,A.mem_chart y⟩
  have e : algebraMap _ X.functionField c.val=(A.transition i y).val.val := congrArg Units.val hc
  rw [A.transition_ratio] at e
  refine ⟨c,?_⟩
  rw [e,Units.val_div_eq_div_val]
  field_simp

/-- Multiplication by a chosen local rational frame, as a linear map
from the true structure sheaf on each open in the trivializing chart. -/
def frameMap (i : X) {V : X.Opens} (h : V≤A.chart i) : Γ(X,V) →ₗ[Γ(X,V)] A.sections V where
  toFun s := ⟨fun x ↦ (A.rationalFrame i).val*evalAt V x s,
    ⟨fun x y ↦ congrArg (fun t ↦ (A.rationalFrame i).val * t) (eval_constant V s x y),fun x ↦ by
      obtain ⟨c,hc⟩ := A.frame_factor (h x.property)
      refine ⟨c.val * (X.presheaf.germ V x x.property s),?_⟩
      rw [hc,map_mul]
      exact mul_assoc _ _ _⟩⟩
  map_add' s t := Subtype.ext (funext fun x ↦ by
    change (A.rationalFrame i).val*evalAt V x (s+t)=_
    rw [map_add,mul_add];rfl)
  map_smul' (s : Γ(X,V)) (t : Γ(X,V)) := by
    apply Subtype.ext
    funext (x : V)
    change (A.rationalFrame i).val*evalAt V x (s*t)=evalAt V x s*((A.rationalFrame i).val*evalAt V x t)
    rw [map_mul,mul_left_comm]

/-- Every local frame trivializes the module on all its subopens, with
no change of coefficient field or restriction to the closed points. -/
theorem frameMap_bijective (i : X) {V : X.Opens} (h : V≤A.chart i) :
    Function.Bijective (A.frameMap i h) := by
  classical
  constructor
  · intro s t eqn
    apply TopCat.Presheaf.section_ext X.sheaf V
    intro x hx
    have es := congrArg (fun u : A.sections V ↦ u.val ⟨x,hx⟩) eqn
    change (A.rationalFrame i).val*evalAt V ⟨x,hx⟩ s=(A.rationalFrame i).val*evalAt V ⟨x,hx⟩ t at es
    exact IsFractionRing.injective (X.presheaf.stalk x) X.functionField
      (mul_left_cancel₀ (A.rationalFrame i).ne_zero es)
  · intro f
    by_cases nv : Nonempty V
    · let _ := nv
      let x₀ : V := Classical.choice nv
      let q := f.val x₀/(A.rationalFrame i).val
      have loc (y : X) (hy : y∈V) : ∃ t : X.presheaf.stalk y, algebraMap _ X.functionField t=q := by
        obtain ⟨b,hb⟩ := f.property.2 ⟨y,hy⟩
        obtain ⟨c,hc⟩ := A.frame_factor (h hy)
        refine ⟨c.inv*b,?_⟩
        change algebraMap _ X.functionField (c.inv*b)=f.val x₀/(A.rationalFrame i).val
        rw [f.property.1 x₀ ⟨y,hy⟩,hb,hc,map_mul]
        have ec : algebraMap _ X.functionField c.inv*algebraMap _ X.functionField c.val=1 := by rw [←map_mul,c.inv_val,map_one]
        apply (eq_div_iff (mul_ne_zero (A.rationalFrame y).ne_zero ((IsUnit.map _ c.isUnit).ne_zero))).mpr
        linear_combination (algebraMap _ X.functionField b*(A.rationalFrame y).val)*ec
      obtain ⟨s,hs,_⟩ := section_of_local X V q loc
      refine ⟨s,Subtype.ext (funext fun y ↦ ?_)⟩
      change (A.rationalFrame i).val*evalAt V y s=f.val y
      have ey := X.algebraMap_germ_eq_germToFunctionField y.property s
      change evalAt V y s=_ at ey
      rw [ey,hs]
      dsimp only [q]
      rw [f.property.1 x₀ y,←mul_div_assoc,mul_div_cancel_left₀ _ (A.rationalFrame i).ne_zero]
    · exact ⟨0,Subtype.ext (funext fun x ↦ (nv ⟨x⟩).elim)⟩

/-- The sectionwise trivialization of the actual module sheaf. -/
def localFrame (i : X) {V : X.Opens} (h : V≤A.chart i) :
    Γ(X,V) ≃ₗ[Γ(X,V)] Γ(A.lineSheaf,V) :=
  LinearEquiv.ofBijective (A.frameMap i h) (A.frameMap_bijective i h)


/-- These free rank-one bases commute with all structure-sheaf
restrictions in the trivializing chart. -/
theorem localFrame_natural (i : X) {U V : X.Opens} (j : U ⟶ V)
    (h : V≤A.chart i) (s : Γ(X,V)) :
    A.lineSheaf.presheaf.map j.op (A.localFrame i h s)=
      A.localFrame i (j.le.trans h) (X.presheaf.map j.op s) := by
  apply Subtype.ext
  funext x
  change (A.rationalFrame i).val*evalAt V (j x) s=
    (A.rationalFrame i).val*evalAt U x (X.presheaf.map j.op s)
  exact congrArg (fun t ↦ (A.rationalFrame i).val*algebraMap (X.presheaf.stalk x.val) X.functionField t)
    (X.presheaf.germ_res_apply j x.val x.property s).symm

end OggCES.J0.CurveCartier.LineFrames
