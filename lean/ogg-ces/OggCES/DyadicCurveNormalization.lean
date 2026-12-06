import OggCES.DyadicChartNormalization
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # The normalization of a curve in a locally unramified dyadic quadratic algebra -/

noncomputable section
namespace OggCES.DyadicCover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Polynomial
open OggCES.DyadicEtaleChart
local prefix:max "↧" => CommRingCat.of

variable {X : Scheme.{0}} [IsIntegral X]

set_option backward.isDefEq.respectTransparency.types false

abbrev genericAlgebra (g : X.functionField) :=
  AdjoinRoot (Polynomial.X^2 - Polynomial.C g : Polynomial X.functionField)

/-- The degree-two generic algebra, regarded as an X-scheme at the generic point. -/
abbrev genericMap (g : X.functionField) : Spec ↧(genericAlgebra g) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField (genericAlgebra g))) ≫ X.fromSpecStalk (genericPoint X)

/-- Local square-class data on a nonempty affine open. The scalar adjusting
the radicand is allowed to have a zero or a pole. -/
def HasSquareChart (g : X.functionField) (V : X.affineOpens) : Prop :=
  ∃ η : genericPoint X ∈ (V : X.Opens), ∃ h : X.functionField, h ≠ 0 ∧
    ∃ w : Γ(X,(V : X.Opens)), IsUnit (1+4*w) ∧
      g = h^2 * (X.presheaf.germ (V : X.Opens) (genericPoint X) η).hom (1+4*w)

private theorem preimage_generic (g : X.functionField) {V : X.Opens} (η : genericPoint X ∈ V) :
    genericMap g ⁻¹ᵁ V = ⊤ := by
  apply le_antisymm le_top
  intro p _
  rw [Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply]
  have hp : X.fromSpecStalk (genericPoint X)
      (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (genericAlgebra g))) p) ∈
      Set.range (X.fromSpecStalk (genericPoint X)) := ⟨_, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hp
  exact hp.mem_open V.2 η

private def sectionsIso (g : X.functionField) {V : X.Opens} (η : genericPoint X ∈ V) :
    Γ(Spec ↧(genericAlgebra g), genericMap g ⁻¹ᵁ V) ≅ ↧(genericAlgebra g) :=
  (Spec ↧(genericAlgebra g)).presheaf.mapIso (eqToIso (preimage_generic g η).symm).op ≪≫
    Scheme.ΓSpecIso _

private theorem app_sectionsIso (g : X.functionField) {V : X.Opens} (η : genericPoint X ∈ V) :
    (genericMap g).app V ≫ (sectionsIso g η).hom =
      X.presheaf.germ V (genericPoint X) η ≫ CommRingCat.ofHom (algebraMap X.functionField (genericAlgebra g)) := by
  have hle : ⊤ ≤ genericMap g ⁻¹ᵁ V := (preimage_generic g η).ge
  simp only [sectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, eqToHom_op]
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map_assoc, Scheme.Hom.comp_appLE, Scheme.fromSpecStalk_app η]
  simp only [Category.assoc, Scheme.Hom.map_appLE_assoc]
  congr 1
  let s := Spec.map (CommRingCat.ofHom (algebraMap X.functionField (genericAlgebra g)))
  rw [show Scheme.Hom.appLE s ⊤ ⊤ le_top = s.appTop from Scheme.Hom.appLE_eq_app _]
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem normal_sections (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (V : X.affineOpens) (η : genericPoint X ∈ (V : X.Opens)) : IsIntegrallyClosed Γ(X,(V : X.Opens)) := by
  have : Nonempty (V : X.Opens) := ⟨⟨_,η⟩⟩
  have : IsDomain Γ(X,(V : X.Opens)) := IsIntegral.component_integral _
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hmax ↦ ?_
  let y : PrimeSpectrum Γ(X,(V : X.Opens)) := ⟨p,hmax.isPrime⟩
  have hy : V.2.fromSpec y ∈ (V : X.Opens) := by
    have hy' : V.2.fromSpec y ∈ Set.range V.2.fromSpec := Set.mem_range_self y
    rwa [V.2.range_fromSpec] at hy'
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨V.2.fromSpec y, hy⟩
  have : IsLocalization p.primeCompl (X.presheaf.stalk (V.2.fromSpec y)) := V.2.isLocalization_stalk' y hy
  exact (normal _).of_equiv
    (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk (V.2.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

set_option maxHeartbeats 1600000 in
private theorem chart_properties [CharZero X.functionField]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (g : X.functionField) (V : X.affineOpens) (chart : HasSquareChart g V) :
    let j := ((genericMap g).normalizationDiagramMap.app (.op (V : X.Opens))).hom
    j.Finite ∧ j.Etale := by
  obtain ⟨η,h,hh,w,unit,eqn⟩ := chart
  let := ((genericMap g).app (V : X.Opens)).hom.toAlgebra
  have : Nonempty (V : X.Opens) := ⟨⟨_,η⟩⟩
  have : IsDomain Γ(X,(V : X.Opens)) := IsIntegral.component_integral _
  have : IsFractionRing Γ(X,(V : X.Opens)) X.functionField := functionField_isFractionRing_of_isAffineOpen X _ V.2
  have : IsIntegrallyClosed Γ(X,(V : X.Opens)) := normal_sections normal V η
  have eq' : g = h^2 * algebraMap Γ(X,(V : X.Opens)) X.functionField (1+4*w) := eqn
  obtain ⟨et,fin,_,_⟩ := kummer_normalization g h hh w unit eq'
  let e : Γ(Spec ↧(genericAlgebra g), genericMap g ⁻¹ᵁ (V : X.Opens)) ≃ₐ[Γ(X,(V : X.Opens))] genericAlgebra g :=
    AlgEquiv.ofRingEquiv (f := (sectionsIso g η).commRingCatIsoToRingEquiv) (fun a ↦ by
      change ((genericMap g).app (V : X.Opens) ≫ (sectionsIso g η).hom) a =
        algebraMap X.functionField (genericAlgebra g) (algebraMap _ X.functionField a)
      rw [app_sectionsIso]
      rfl)
  let e' := (AlgEquiv.mapIntegralClosure e).symm
  exact ⟨RingHom.finite_algebraMap.mpr (Module.Finite.equiv e'.toLinearEquiv),
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_equiv e')⟩

set_option backward.isDefEq.respectTransparency false in
private theorem of_affine_normalization_charts {Z Y : Scheme.{0}} (φ : Z ⟶ Y) [QuasiCompact φ]
    [QuasiSeparated φ] {ι : Type} (V : ι → Y.affineOpens) (cover : (⨆ i, (V i : Y.Opens)) = ⊤)
    (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    (charts : ∀ i, P (Spec.map (φ.normalizationDiagramMap.app (.op (V i : Y.Opens))))) :
    P φ.fromNormalization := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _ cover]
  intro i
  let U := V i
  let e := IsOpenImmersion.isoOfRangeEq (φ.fromNormalization ⁻¹ᵁ (U : Y.Opens)).ι (φ.normalizationOpenCover.f U)
    (by simpa using congr($(φ.fromNormalization_preimage U).1))
  rw [← MorphismProperty.cancel_left_of_respectsIso P e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso P _ U.2.isoSpec.hom]
  convert! charts i using 1
  rw [← cancel_mono U.2.fromSpec]
  simp [IsAffineOpen.isoSpec_hom, e, Scheme.Hom.ι_fromNormalization, U]

set_option backward.isDefEq.respectTransparency false in
/-- Elementary local equations imply that the global scheme-theoretic
normalization in the given quadratic generic algebra is finite étale. -/
theorem finite_etale_normalization [CharZero X.functionField]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (g : X.functionField) {ι : Type} (V : ι → X.affineOpens)
    (cover : (⨆ i, (V i : X.Opens)) = ⊤) (charts : ∀ i, HasSquareChart g (V i)) :
    IsFinite (genericMap g).fromNormalization ∧ Etale (genericMap g).fromNormalization := by
  constructor
  · apply of_affine_normalization_charts (genericMap g) V cover (P := @IsFinite)
    exact fun i ↦ (IsFinite.SpecMap_iff _).mpr (chart_properties normal g (V i) (charts i)).1
  · apply of_affine_normalization_charts (genericMap g) V cover (P := @Etale)
    exact fun i ↦ (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (chart_properties normal g (V i) (charts i)).2

end OggCES.DyadicCover

