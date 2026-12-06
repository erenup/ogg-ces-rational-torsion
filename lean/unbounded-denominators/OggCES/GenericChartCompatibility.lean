module

public import OggCES.AffineResidueComparison

/-! Change of open chart on the intrinsic generic stalk. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CompactWeil
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

theorem generic_stalk_map_surjective {X : Scheme.{0}} [IsIntegral X] {p : X}
    (hp : p = genericPoint X) : Function.Surjective (algebraMap (X.presheaf.stalk p) X.functionField) := by
  subst p
  change Function.Surjective (X.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint X))).hom
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact fun z ↦ ⟨z,rfl⟩

theorem openFunctionEquiv_comp {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g] (x : Z.functionField) :
    openFunctionEquiv (f ≫ g) x = openFunctionEquiv f (openFunctionEquiv g x) := by
  let p := genericPoint X
  let q := f p
  obtain ⟨b,rfl⟩ := generic_stalk_map_surjective
    (X := Z) (p := g q) (genericPoint_eq_of_isOpenImmersion (f ≫ g)) x
  rw [openFunctionEquiv_stalk g q,openFunctionEquiv_stalk f p]
  refine (openFunctionEquiv_stalk (f ≫ g) p b).trans ?_
  exact congrArg (fun h : Z.presheaf.stalk (g q) ⟶ X.presheaf.stalk p ↦
    (X.presheaf.stalkSpecializes (genericPoint_specializes p)).hom (h.hom b)) (Scheme.Hom.stalkMap_comp f g p)

theorem affineFunctions_constants (R S : CommRingCat.{0}) [IsDomain R] [IsDomain S]
    (f : R ⟶ S) [IsOpenImmersion (Spec.map f)] (r : R) :
    openFunctionEquiv (Spec.map f) (algebraMap R (Spec R).functionField r) =
      algebraMap S (Spec S).functionField (f.hom r) := by
  let p := genericPoint (Spec S)
  let q := (Spec.map f) p
  have at_generic (T : CommRingCat.{0}) [IsDomain T] (x : Spec T) (t : T) :
      algebraMap ((Spec T).presheaf.stalk x) (Spec T).functionField (StructureSheaf.toStalk T x t) =
        algebraMap T (Spec T).functionField t := by
    change (StructureSheaf.toStalk T x ≫ (Spec T).presheaf.stalkSpecializes (genericPoint_specializes x)).hom t = _
    dsimp only [StructureSheaf.toStalk]
    erw [Category.assoc,(structurePresheafInCommRingCat T).germ_stalkSpecializes]
    rfl
  rw [← at_generic R q r,openFunctionEquiv_stalk (Spec.map f) p,← at_generic S p (f.hom r)]
  refine congrArg ((Spec S).presheaf.stalkSpecializes (genericPoint_specializes p)).hom ?_
  exact congrArg (fun h : R ⟶ (Spec S).presheaf.stalk p ↦ h.hom r) (stalkMap_toStalk f p)

variable {X : Scheme.{0}} [IsIntegral X]
def affineGenericField (R : CommRingCat.{0}) [IsDomain R] (i : Spec R ⟶ X) [IsOpenImmersion i]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] : X.functionField ≃+* K :=
  (openFunctionEquiv i).trans (IsLocalization.algEquiv (nonZeroDivisors R) (Spec R).functionField K).toRingEquiv

theorem affineFunctionEquiv_refine (R S : CommRingCat.{0}) [IsDomain R] [IsDomain S]
    (i : Spec R ⟶ X) [IsOpenImmersion i] (f : R ⟶ S) [IsOpenImmersion (Spec.map f)]
    (K : Type) [Field K] [Algebra R K] [Algebra S K] [IsFractionRing R K] [IsFractionRing S K]
    (hc : ∀ r : R, algebraMap S K (f.hom r) = algebraMap R K r) (x : X.functionField) :
    affineGenericField S (Spec.map f ≫ i) K x = affineGenericField R i K x := by
  let g := openFunctionEquiv (Spec.map f)
  let e := IsLocalization.algEquiv (nonZeroDivisors R) (Spec R).functionField K
  let h := IsLocalization.algEquiv (nonZeroDivisors S) (Spec S).functionField K
  have he : h.toRingHom.comp g.toRingHom = e.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro r
    change h (g (algebraMap R _ r)) = e (algebraMap R _ r)
    rw [show g (algebraMap R _ r) = algebraMap S _ (f.hom r) from affineFunctions_constants R S f r,
      h.commutes,e.commutes,hc]
  change h (openFunctionEquiv (Spec.map f ≫ i) x) = e (openFunctionEquiv i x)
  rw [openFunctionEquiv_comp]
  exact congrArg (fun φ : (Spec R).functionField →+* K ↦ φ (openFunctionEquiv i x)) he

end OggCES.J0.CompactWeil
