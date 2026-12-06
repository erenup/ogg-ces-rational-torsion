import OggCES.CurveCartierSheaf

/-! Regular transition functions for Cartier equations on an integral scheme. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology

variable (X : Scheme.{0}) [IsIntegral X]

/-- Rational functions which are units at all points of an open set. -/
def regularOn (U : X.Opens) : Subgroup X.functionFieldˣ where
  carrier := {u | ∀ x∈U, u∈regularUnits X x}
  one_mem' x _ := (regularUnits X x).one_mem
  mul_mem' h h' x hx := (regularUnits X x).mul_mem (h x hx) (h' x hx)
  inv_mem' h x hx := (regularUnits X x).inv_mem (h x hx)

lemma generic_mem (V : X.Opens) [Nonempty V] : genericPoint X ∈ V :=
  ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)

lemma meet_nonempty (U V : X.Opens) [Nonempty U] [Nonempty V] : Nonempty (U ⊓ V : X.Opens) :=
  ⟨⟨genericPoint X,generic_mem X U,generic_mem X V⟩⟩

lemma rational_restrict {U V : X.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U) (s : Γ(X,U)) :
    X.germToFunctionField V (X.presheaf.map i.op s) = X.germToFunctionField U s :=
  X.presheaf.germ_res_apply i (genericPoint X) (generic_mem X V) s

/-- A rational function regular in each stalk over an open is a genuine
section of its structure sheaf, constructed by gluing local representatives. -/
theorem section_of_local (U : X.Opens) [Nonempty U] (q : X.functionField)
    (h : ∀ x∈U, ∃ a : X.presheaf.stalk x, algebraMap _ X.functionField a=q) :
    ∃! s : Γ(X,U), X.germToFunctionField U s=q := by
  classical
  have localRep (x : U) : ∃ (W : X.Opens) (_ : x.val∈W) (i : W ⟶ U)
      (s : Γ(X,W)), ∀ (_ : Nonempty W), X.germToFunctionField W s=q := by
    obtain ⟨a,ha⟩ := h x.val x.property
    obtain ⟨V,xV,t,ht⟩ := X.presheaf.exists_germ_eq a
    let _ : Nonempty V := ⟨⟨_,xV⟩⟩
    let W : X.Opens := V⊓U
    let i : W ⟶ V := homOfLE inf_le_left
    refine ⟨W,⟨xV,x.property⟩,homOfLE inf_le_right,X.presheaf.map i.op t,fun _ ↦ ?_⟩
    rw [rational_restrict,←X.algebraMap_germ_eq_germToFunctionField xV t,ht,ha]
  choose W wx i s hs using localRep
  have ne (x : U) : Nonempty (W x) := ⟨⟨x.val,wx x⟩⟩
  have comp : TopCat.Presheaf.IsCompatible X.presheaf W s := by
    intro x y
    let _ := ne x
    let _ := ne y
    let _ := meet_nonempty X (W x) (W y)
    apply X.germToFunctionField_injective (W x⊓W y)
    rw [rational_restrict,rational_restrict,hs x (ne x),hs y (ne y)]
  obtain ⟨a,ra,_⟩ := X.sheaf.existsUnique_gluing' W U i (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x,hx⟩,wx ⟨x,hx⟩⟩) s comp
  let x : U := Classical.choice ‹Nonempty U›
  let _ := ne x
  have rx : X.presheaf.map (i x).op a=s x := ra x
  have r : X.germToFunctionField U a = q :=
    (rational_restrict X (i x) a).symm.trans
      ((congrArg (X.germToFunctionField (W x)) rx).trans (hs x (ne x)))
  exact ⟨a,r,fun b hb ↦ X.germToFunctionField_injective U (hb.trans r.symm)⟩

def unitsToRational (U : X.Opens) [Nonempty U] : Γ(X,U)ˣ →* X.functionFieldˣ :=
  Units.map (X.germToFunctionField U).hom.toMonoidHom

/-- On every nonempty open of the integral scheme, the genuine regular units
are exactly the rational functions which lie in all its stalk unit groups. -/
theorem unit_image (U : X.Opens) [Nonempty U] :
    (unitsToRational X U).range = regularOn X U := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩ x hx
    exact ⟨Units.map (X.presheaf.germ U x hx).hom.toMonoidHom v,Units.ext (X.algebraMap_germ_eq_germToFunctionField hx v.val)⟩
  · intro hu
    have loc (x : X) (hx : x∈U) : ∃ a : (X.presheaf.stalk x)ˣ, algebraMap _ X.functionField a.val=u.val := by
      obtain ⟨a,ea⟩ := hu x hx
      exact ⟨a,congrArg Units.val ea⟩
    obtain ⟨s,hs,_⟩ := section_of_local X U u.val (fun x hx ↦ by obtain ⟨a,ea⟩ := loc x hx;exact ⟨a.val,ea⟩)
    have un : IsUnit s := by
      apply X.toRingedSpace.isUnit_of_isUnit_germ
      intro x hx
      obtain ⟨a,ea⟩ := loc x hx
      have eqn : X.presheaf.germ U x hx s=a.val := by
        apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
        rw [X.algebraMap_germ_eq_germToFunctionField hx,hs,ea]
      exact eqn ▸ a.isUnit
    obtain ⟨v,hv⟩ := un
    exact ⟨v,Units.ext ((congrArg (X.germToFunctionField U) hv).trans hs)⟩

/-- Rational realization of the structure sheaf's unit sections. -/
def unitEquiv (U : X.Opens) [Nonempty U] : Γ(X,U)ˣ ≃* regularOn X U :=
  (MonoidHom.ofInjective (f:=unitsToRational X U) (fun _ _ h ↦ Units.ext
    (X.germToFunctionField_injective U (congrArg Units.val h)))).trans (MulEquiv.subgroupCongr (unit_image X U))

end OggCES.J0.CurveCartier
