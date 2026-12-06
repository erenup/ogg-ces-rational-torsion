import OggCES.RelativeFieldPicard

/-! The presheaf of isomorphism classes of locally trivial rank-one
module sheaves, with actual sheaf pullback along arbitrary scheme maps. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable {X Y Z : Scheme.{0}}

/-- A line module trivializes on an open neighborhood of every point. -/
def LocallyTrivialLine (M : X.Modules) : Prop := ∀ x : X, ∃ U : X.Opens,
  x ∈ U ∧ Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

theorem locallyTrivialLine_unit (X : Scheme.{0}) : LocallyTrivialLine (SheafOfModules.unit X.ringCatSheaf) :=
  fun _ ↦ ⟨⊤,trivial,⟨pullUnit _⟩⟩

theorem LocallyTrivialLine.pullback {M : Y.Modules} (h : LocallyTrivialLine M) (f : X ⟶ Y) :
    LocallyTrivialLine ((Scheme.Modules.pullback f).obj M) := by
  intro x
  obtain ⟨U,hU,⟨triv⟩⟩ := h (f x)
  let V := f ⁻¹ᵁ U
  let g := f.resLE U V le_rfl
  refine ⟨V,hU,⟨?_⟩⟩
  exact (Scheme.Modules.pullbackComp V.ι f).app M ≪≫
    (Scheme.Modules.pullbackCongr (f.resLE_comp_ι (U:=U) (V:=V) le_rfl).symm).app M ≪≫
    ((Scheme.Modules.pullbackComp g U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback g).mapIso triv ≪≫ pullUnit g

abbrev LocalLineBundle (X : Scheme.{0}) := {M : X.Modules // LocallyTrivialLine M}

def localLineIso (X : Scheme.{0}) : Setoid (LocalLineBundle X) where
  r M L := Nonempty (M.val ≅ L.val)
  iseqv := ⟨fun M ↦ ⟨Iso.refl M.val⟩,fun ⟨e⟩ ↦ ⟨e.symm⟩,fun ⟨e⟩ ⟨g⟩ ↦ ⟨e.trans g⟩⟩

def LocalLineClasses (X : Scheme.{0}) := Quotient (localLineIso X)

def pullLineClass (f : X ⟶ Y) : LocalLineClasses Y → LocalLineClasses X :=
  Quotient.map (fun L ↦ ⟨(Scheme.Modules.pullback f).obj L.val,L.property.pullback f⟩)
    fun _ _ ⟨e⟩ ↦ ⟨(Scheme.Modules.pullback f).mapIso e⟩

def unitLineClass (X : Scheme.{0}) : LocalLineClasses X :=
  Quotient.mk _ ⟨_,locallyTrivialLine_unit X⟩

@[simp] theorem pullLineClass_unit (f : X ⟶ Y) : pullLineClass f (unitLineClass Y) = unitLineClass X :=
  Quotient.sound ⟨pullUnit f⟩

@[simp] theorem pullLineClass_id (a : LocalLineClasses X) : pullLineClass (𝟙 X) a = a :=
  Quotient.inductionOn a fun L ↦ Quotient.sound ⟨(Scheme.Modules.pullbackId X).app L.val⟩

theorem pullLineClass_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : LocalLineClasses Z) :
    pullLineClass (f ≫ g) a = pullLineClass f (pullLineClass g a) :=
  Quotient.inductionOn a fun L ↦ Quotient.sound ⟨((Scheme.Modules.pullbackComp f g).app L.val).symm⟩

/-- All schemes may serve as test objects, including nonreduced ones. -/
def localLinePresheaf : Scheme.{0}ᵒᵖ ⥤ Type 1 where
  obj T := LocalLineClasses T.unop
  map f := ↾(pullLineClass f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ (fun _ ↦ pullLineClass_id _)
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun _ ↦ pullLineClass_comp g.unop f.unop _)

/-- Restriction of a rank-one atlas to a whole chart gives a sheaf
isomorphism, assembled from its sectionwise linear trivializations. -/
def RankOneAtlas.isoOnChart {M : X.Modules} (L : RankOneAtlas M) (x : X) :
    Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf) (L.chart x).ι ≅ M.restrict (L.chart x).ι := by
  let U := L.chart x
  let unitM := Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf) U.ι
  let b (W : U.toScheme.Opens) : Γ(unitM,W) →ₗ[Γ(U.toScheme,W)] Γ(M.restrict U.ι,W) :=
    { toFun := L.basis x (U.ι ''ᵁ W) (U.ι_image_le W)
      map_add' := (L.basis x _ _).map_add
      map_smul' := fun r s ↦ (L.basis x _ _).map_smul ((U.ι.appIso W).inv r) s }
  let e : Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf) U.ι ⟶ M.restrict U.ι :=
    { val :=
      { app := fun W ↦ ModuleCat.ofHom (X:=Γ(unitM,W.unop)) (Y:=Γ(M.restrict U.ι,W.unop))
          (R:=Γ(U.toScheme,W.unop)) (b W.unop)
        naturality := fun j ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦
          (L.naturality x (U.ι.opensFunctor.map j.unop) _ s).symm } }
  let : IsIso e := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro W
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (L.basis x (U.ι ''ᵁ W) (U.ι_image_le W)).bijective
  exact asIso e

theorem RankOneAtlas.locallyTrivial {M : X.Modules} (L : RankOneAtlas M) : LocallyTrivialLine M :=
  fun x ↦ ⟨L.chart x,L.mem_chart x,⟨((Scheme.Modules.restrictFunctorIsoPullback (L.chart x).ι).app M).symm ≪≫
    (L.isoOnChart x).symm ≪≫ Scheme.Modules.restrictUnitIso (L.chart x).ι⟩⟩

def toLocalLineClass (X : Scheme.{0}) : Picard X → LocalLineClasses X :=
  Quotient.map (fun L ↦ ⟨L.val,L.property.some.locallyTrivial⟩) fun _ _ h ↦ h

theorem toLocalLineClass_injective (X : Scheme.{0}) : Function.Injective (toLocalLineClass X) :=
  fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound (Quotient.exact (s:=localLineIso X) h)

end OggCES.J0.CurveCartier
