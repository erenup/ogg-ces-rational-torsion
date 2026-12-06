import OggCES.SquareChartBaseChange
import Definitions.Def_AlgebraicCurve_SemistableModel
import OggCES.ProperGaloisPointDescent

/-! # Evaluating local Kummer charts on a valuative extension of the generic point -/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve IsLocalRing
namespace OggCES.DyadicCover
local prefix:max "↧" => CommRingCat.of
variable {X : Scheme.{0}} [IsIntegral X]

set_option backward.isDefEq.respectTransparency.types false in
/-- The generic point over an affine base has the prescribed map on scalars. -/
theorem fromSpecStalk_comp_affineBase {B : Type} [CommRing B] (f : X ⟶ Spec ↧B) :
    X.fromSpecStalk (genericPoint X) ≫ f = Spec.map (CommRingCat.ofHom (SemistableModel.baseToFunctionField f)) := by
  let η := genericPoint X
  let γ := CommRingCat.ofHom (SemistableModel.baseToFunctionField f)
  have scalar : γ = (Scheme.ΓSpecIso ↧B).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ η trivial := by ext; rfl
  have spec : (Spec.map γ).appTop = (Scheme.ΓSpecIso ↧B).hom ≫ γ ≫ (Scheme.ΓSpecIso X.functionField).inv := by
    rw [← Iso.inv_comp_eq]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  apply ext_of_isAffine
  have top : (Spec (X.presheaf.stalk (genericPoint X))).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (X.presheaf.stalk (genericPoint X))).Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show (homOfLE _).op = 𝟙 (Opposite.op ⊤) from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id _ _
  rw [Scheme.Hom.comp_appTop,Scheme.fromSpecStalk_appTop,top,Category.comp_id,spec,scalar]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rfl

/-- A morphism from an affine test scheme evaluates every section on an
open containing the whole image in the coordinate ring of the test scheme. -/
private def chartValue {R : CommRingCat.{0}} (f : Spec R ⟶ X) (U : X.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    Γ(X,U) ⟶ R := f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso R).hom

omit [IsIntegral X] in
private theorem chartValue_congr {R : CommRingCat.{0}} {f g : Spec R ⟶ X} (e : f = g) (U : X.Opens)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) : chartValue f U hf = chartValue g U hg := by
  subst g; rfl

set_option backward.isDefEq.respectTransparency.types false in
omit [IsIntegral X] in
private theorem chartValue_specMap {R E : CommRingCat.{0}} (v : Spec R ⟶ X)
    (a : R ⟶ E) (U : X.Opens) (hv : ⊤ ≤ v ⁻¹ᵁ U) :
    chartValue v U hv ≫ a =
      chartValue (Spec.map (a) ≫ v) U (fun _ _ ↦ hv trivial) := by
  unfold chartValue
  rw [Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc]
  have h : (Spec.map (a)).appTop =
      (Spec.map (a)).appLE ⊤ ⊤ le_top := (Scheme.Hom.appLE_eq_app _).symm
  rw [h,Scheme.Hom.appLE_comp_appLE]

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartValue_generic (U : X.Opens) (hη : genericPoint X ∈ U) :
    let v := X.fromSpecStalk (genericPoint X)
    let top := (Scheme.preimage_eq_top_of_closedPoint_mem v (by simpa only [v,Scheme.fromSpecStalk_closedPoint] using hη)).ge
    chartValue v U top = X.presheaf.germ U (genericPoint X) hη := by
  intro v top
  unfold chartValue
  dsimp only [v,Scheme.Hom.appLE]
  rw [Scheme.fromSpecStalk_app hη]
  simp only [Category.assoc,← Functor.map_comp_assoc]
  have e : (homOfLE (le_top : v ⁻¹ᵁ U ≤ ⊤)).op ≫ (homOfLE top).op = 𝟙 _ := Subsingleton.elim _ _
  rw [e,CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id,Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in
/-- Let the generic point of a proper scheme map to the fraction field of
a valuation ring. Every chart about its valuative centre evaluates in that
ring. In particular the same radicand is a square times a unit congruent
to one modulo four in the valuation ring itself. -/
theorem HasLocalSquareCharts.at_valuation_ring
    {B R E : Type} [CommRing B] [CommRing R] [IsDomain R] [ValuationRing R]
    [Field E] [Algebra R E] [IsFractionRing R E] (f : X ⟶ Spec ↧B) [IsProper f]
    (τ : X.functionField →+* E) (σ : B →+* R)
    (scalars : τ.comp (SemistableModel.baseToFunctionField f) = (algebraMap R E).comp σ)
    {g : X.functionField} (charts : HasLocalSquareCharts g) :
    ∃ (a : X.functionFieldˣ) (w : R), IsUnit (1+4*w) ∧
      τ g = (τ a.val)^2 * (1+4*algebraMap R E w) := by
  let η := genericPoint X
  let v := X.fromSpecStalk η
  let i := algebraMap R E
  let x := Spec.map (CommRingCat.ofHom τ) ≫ v
  let s := Spec.map (CommRingCat.ofHom σ)
  have sq : x ≫ f = Spec.map (CommRingCat.ofHom i) ≫ s := by
    change (Spec.map _ ≫ X.fromSpecStalk (genericPoint X)) ≫ f = _ ≫ Spec.map _
    rw [Category.assoc,fromSpecStalk_comp_affineBase,← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext scalars)
  obtain ⟨z,⟨lift,_⟩,_⟩ := J0.proper_valuation_extension f s x sq
  obtain ⟨U,hu,ηU,t,tn,w,uw,eqn⟩ := charts (z (closedPoint R))
  have ztop := (Scheme.preimage_eq_top_of_closedPoint_mem z hu).ge
  have vtop := (Scheme.preimage_eq_top_of_closedPoint_mem v (by simpa only [v,Scheme.fromSpecStalk_closedPoint] using ηU)).ge
  let ψ := (chartValue z (U : X.Opens) ztop).hom
  have eqv : chartValue z (U : X.Opens) ztop ≫ CommRingCat.ofHom i =
      X.presheaf.germ _ η ηU ≫ CommRingCat.ofHom τ := by
    calc
      _ = _ := chartValue_specMap z (CommRingCat.ofHom i) (U : X.Opens) ztop
      _ = _ := chartValue_congr lift (U : X.Opens) _ (fun _ _ ↦ vtop trivial)
      _ = _ := (chartValue_specMap v (CommRingCat.ofHom τ) (U : X.Opens) vtop).symm
      _ = _ := congrArg (· ≫ CommRingCat.ofHom τ) (chartValue_generic (U : X.Opens) ηU)
  have ew : i (ψ w) = τ ((X.presheaf.germ _ η ηU).hom w) := ConcreteCategory.congr_hom eqv w
  refine ⟨Units.mk0 t tn,ψ w,?_,?_⟩
  · simpa only [map_add,map_one,map_mul,map_ofNat] using uw.map ψ
  · change τ g = (τ t)^2 * (1+4*i (ψ w))
    rw [eqn,map_mul,map_pow,ew]
    simp only [η,map_add,map_one,map_mul,map_ofNat]

end OggCES.DyadicCover

