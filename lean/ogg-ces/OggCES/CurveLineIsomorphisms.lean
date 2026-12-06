import OggCES.CurveLineSheaf

/-! Change of rational frame as an isomorphism of module sheaves. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier.LineFrames
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable {X : Scheme.{0}} [IsIntegral X] (A B : LineFrames X)
attribute [local instance] objectModule fractionModule

/-- Rational multipliers carrying the two local lattices into each other
isomorphically in all actual local rings. -/
def IsFrameMultiplier (c : X.functionFieldˣ) : Prop :=
  ∀ x, c*A.rationalFrame x/B.rationalFrame x∈regularUnits X x

theorem class_eq_iff_multiplier : A.classOf=B.classOf ↔ ∃ c, A.IsFrameMultiplier B c := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := QuotientGroup.eq.mp h
    refine ⟨c,fun x ↦ ?_⟩
    have eqn := congrArg (fun d : divisors X ↦ d.val x) hc
    change equation X x c=(equation X x (A.rationalFrame x))⁻¹*(equation X x (B.rationalFrame x)) at eqn
    apply (QuotientGroup.eq_one_iff _).mp
    change equation X x (c*A.rationalFrame x/B.rationalFrame x)=1
    rw [map_div,map_mul,eqn]
    simp
  · rintro ⟨c,h⟩
    apply QuotientGroup.eq.mpr
    refine ⟨c,Subtype.ext (funext fun x ↦ ?_)⟩
    have eqn : equation X x (c*A.rationalFrame x/B.rationalFrame x)=1 :=
      (QuotientGroup.eq_one_iff _).mpr (h x)
    rw [map_div,map_mul,div_eq_one] at eqn
    change equation X x c=(equation X x (A.rationalFrame x))⁻¹*equation X x (B.rationalFrame x)
    rw [←eqn]
    simp

theorem multiplier_inverse {c : X.functionFieldˣ} (h : A.IsFrameMultiplier B c) :
    B.IsFrameMultiplier A c⁻¹ := by
  intro x
  convert (regularUnits X x).inv_mem (h x) using 1
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

/-- The isomorphism on a chart multiplies the section by one global rational
function; hence it is independent of the choice of local trivialization. -/
def changeFrame (c : X.functionFieldˣ) (h : A.IsFrameMultiplier B c) (U : X.Opens) :
    A.sections U →ₗ[Γ(X,U)] B.sections U where
  toFun s := ⟨fun x ↦ c.val*s.val x,
    ⟨fun x y ↦ congrArg (fun t ↦ c.val*t) (s.property.1 x y),fun x ↦ by
      obtain ⟨b,hb⟩ := s.property.2 x
      obtain ⟨u,hu⟩ := h x.val
      have eqn : algebraMap (X.presheaf.stalk x.val) X.functionField u.val =
          (c*A.rationalFrame x.val/B.rationalFrame x.val).val := congrArg Units.val hu
      refine ⟨u.val*b,?_⟩
      dsimp only
      rw [hb,map_mul,eqn,Units.val_div_eq_div_val,Units.val_mul]
      field_simp⟩⟩
  map_add' s t := Subtype.ext (funext fun x ↦ mul_add _ _ _)
  map_smul' r s := by
    apply Subtype.ext
    funext x
    exact mul_left_comm _ _ _

/-- A change of rational frame defines an actual morphism in the category
of sheaves of modules over the scheme. -/

def changeFrameHom (c : X.functionFieldˣ) (h : A.IsFrameMultiplier B c) :
    A.lineSheaf ⟶ B.lineSheaf where
  val := {
    app := fun U ↦ ModuleCat.ofHom (A.changeFrame B c h U.unop)
    naturality := fun _ ↦ by ext s;rfl }

/-- Multiplication by the inverse rational function gives the genuine inverse
sheaf morphism. -/
def changeFrameIso (c : X.functionFieldˣ) (h : A.IsFrameMultiplier B c) :
    A.lineSheaf ≅ B.lineSheaf where
  hom := A.changeFrameHom B c h
  inv := B.changeFrameHom A c⁻¹ (A.multiplier_inverse B h)
  hom_inv_id := by
    apply Scheme.Modules.hom_ext
    intro U
    ext s
    apply Subtype.ext
    funext x
    change (c⁻¹).val*(c.val*s.val x)=s.val x
    rw [←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  inv_hom_id := by
    apply Scheme.Modules.hom_ext
    intro U
    ext s
    apply Subtype.ext
    funext x
    change c.val*((c⁻¹).val*s.val x)=s.val x
    rw [←mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]

theorem nonempty_iso_of_class_eq (eqn : A.classOf=B.classOf) : Nonempty (A.lineSheaf ≅ B.lineSheaf) := by
  obtain ⟨c,h⟩ := (A.class_eq_iff_multiplier B).mp eqn
  exact ⟨A.changeFrameIso B c h⟩

end OggCES.J0.CurveCartier.LineFrames
