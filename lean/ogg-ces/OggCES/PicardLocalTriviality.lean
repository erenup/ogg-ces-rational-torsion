import OggCES.PicardPullbackFunctor

/-! A line module that becomes free on open subschemes has a rank-one
atlas on its sections; thus the line-bundle presheaf recovers the
intrinsic Picard classes constructed from sectionwise frames. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable {X : Scheme.{0}} (U : X.Opens)
local notation "𝒪" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)
local notation "adj" => Scheme.Modules.restrictAdjunction U.ι
local notation "push" => Scheme.Modules.pushforward U.ι

def restrictUnitSections (M : X.Modules) {V : X.Opens} (h : V ≤ U) :
    Γ(M,V) ≃ₗ[Γ(X,V)] Γ((push).obj (M.restrict U.ι),V) := by
  let a := (adj).unit.app M
  let m : Γ(M,V) →ₗ[Γ(X,V)] Γ((push).obj (M.restrict U.ι),V) :=
    { toFun := a.app V
      map_add' := (a.app V).hom.map_add
      map_smul' := a.app_smul }
  apply LinearEquiv.ofBijective m
  have hi : IsIso (a.app V) := by
    rw [show a = (adj).unit.app M from rfl, Scheme.Modules.restrictAdjunction_unit_app_app]
    have eq : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf,U.opensRange_ι,inf_eq_right.mpr h]
    rw [show homOfLE (U.ι.image_preimage_le V) = eqToHom eq from Subsingleton.elim _ _]
    exact Functor.map_isIso _ _
  exact (ConcreteCategory.isIso_iff_bijective _).mp hi

variable {M : X.Modules}
section Frame
def localFrameSections (e : Scheme.Modules.restrict 𝒪 U.ι ≅ M.restrict U.ι) {V : X.Opens} (h : V ≤ U) : Γ(X,V) ≃ₗ[Γ(X,V)] Γ(M,V) := by
  let b : Γ((push).obj (Scheme.Modules.restrict 𝒪 U.ι),V) ≃ₗ[Γ(X,V)] Γ((push).obj (M.restrict U.ι),V) :=
    sectionIso ((push).mapIso e) V
  exact ((restrictUnitSections U 𝒪 h).trans b).trans (restrictUnitSections U M h).symm

theorem localFrameSections_lift (e : Scheme.Modules.restrict 𝒪 U.ι ≅ M.restrict U.ι) {V : X.Opens} (h : V ≤ U) (s : Γ(X,V)) :
    ((adj).unit.app M).app V (localFrameSections U e h s) =
      (((adj).unit.app 𝒪) ≫ (push).map e.hom).app V s := by
  change (restrictUnitSections U M h) ((restrictUnitSections U M h).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem localFrameSections_natural (e : Scheme.Modules.restrict 𝒪 U.ι ≅ M.restrict U.ι) {V W : X.Opens} (i : V ⟶ W) (h : W ≤ U) (s : Γ(X,W)) :
    M.presheaf.map i.op (localFrameSections U e h s) =
      localFrameSections U e (i.le.trans h) (X.presheaf.map i.op s) := by
  apply (restrictUnitSections U M (i.le.trans h)).injective
  change ((adj).unit.app M).app V _ = ((adj).unit.app M).app V _
  let η := (adj).unit.app M
  let φ := (adj).unit.app 𝒪 ≫ (push).map e.hom
  have a := (RankOneAtlas.hom_natural η i (localFrameSections U e h s)).symm
  have b := congrArg (fun t ↦ ((push).obj (M.restrict U.ι)).presheaf.map i.op t) (localFrameSections_lift U e h s)
  have c := RankOneAtlas.hom_natural φ i s
  exact a.trans (b.trans (c.trans (localFrameSections_lift U e (i.le.trans h) _).symm))

end Frame

def LocallyTrivialLine.atlas (L : LocallyTrivialLine M) : RankOneAtlas M := by
  choose chart mem iso using L
  let E (i : X) : Scheme.Modules.restrict 𝒪 (chart i).ι ≅ M.restrict (chart i).ι :=
    Scheme.Modules.restrictUnitIso _ ≪≫ (iso i).some.symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (chart i).ι).app M).symm
  exact ⟨chart,mem,fun i _ h ↦ localFrameSections _ (E i) h,fun i _ _ j h s ↦ localFrameSections_natural _ (E i) j h s⟩

theorem locallyTrivialLine_iff_atlas (M : X.Modules) : LocallyTrivialLine M ↔ Nonempty (RankOneAtlas M) :=
  ⟨fun h ↦ ⟨h.atlas⟩,fun ⟨a⟩ ↦ a.locallyTrivial⟩

def picardPresheafValue (X : Scheme.{0}) : Picard X ≃ LocalLineClasses X where
  toFun := toLocalLineClass X
  invFun := Quotient.map (fun L ↦ ⟨L.val,⟨L.property.atlas⟩⟩) fun _ _ h ↦ h
  left_inv := fun a ↦ Quotient.inductionOn a fun _ ↦ rfl
  right_inv := fun a ↦ Quotient.inductionOn a fun _ ↦ rfl

end OggCES.J0.CurveCartier
