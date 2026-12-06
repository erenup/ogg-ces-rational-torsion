import OggCES.IntegralNormalizedModel
import OggCES.ProperNormalizedModel
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! Local regularity of the proper geometrically integral Fourier curve. -/

section
noncomputable section

namespace OggCES.J0.NormalizedCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTate IntermediateField
open scoped Polynomial IntermediateField RatFunc IntermediateField.algebraAdjoinAdjoin

theorem chart_dedekind_of_finite {k F : Type*} [Field k] [Field F] [Algebra k F]
    (a : F) (ha : Transcendental k a) [FiniteDimensional k⟮a⟯ F] [Algebra.IsSeparable k⟮a⟯ F] :
    IsDedekindDomain (normalizedLine k a) := by
  let e := Polynomial.algEquivOfTranscendental k a ha
  let : IsPrincipalIdealRing (line k a) := IsPrincipalIdealRing.of_surjective e e.surjective
  let : Algebra (line k a) k⟮a⟯ := by unfold line; infer_instance
  let : IsFractionRing (line k a) k⟮a⟯ := by unfold line; infer_instance
  let : IsScalarTower (line k a) k⟮a⟯ F := IsScalarTower.of_algebraMap_eq' rfl
  exact IsIntegralClosure.isDedekindDomain (line k a) k⟮a⟯ F (normalizedLine k a)

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.finiteField constantTower
variable (L : Type) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0)

private theorem charZero_intermediate {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K]
    (A : IntermediateField K E) : CharZero A :=
  charZero_of_injective_ringHom (f := algebraMap K A) (algebraMap K A).injective

theorem chart_dedekind (a : field L N hN) (ha : Transcendental L a) :
    IsDedekindDomain (normalizedLine L a) := by
  letI : Algebra L (field L N hN) := (field L N hN).toSubalgebra.algebra
  let : FiniteDimensional L⟮a⟯ (field L N hN) := FunctionField.finiteDimensional_of_adjoin_transcendental ha
  let : CharZero L⟮a⟯ := charZero_intermediate (K := L) (E := field L N hN) L⟮a⟯
  let : Algebra.IsAlgebraic L⟮a⟯ (field L N hN) := Algebra.IsAlgebraic.of_finite _ _
  let : Algebra.IsSeparable L⟮a⟯ (field L N hN) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact chart_dedekind_of_finite a ha

set_option backward.isDefEq.respectTransparency false in
theorem stalk_of_dedekind_chart {X : Scheme.{0}} (R : CommRingCat) [IsDedekindDomain R]
    (i : Spec R ⟶ X) [IsOpenImmersion i] (p : Spec R) :
    IsRegularLocalRing (X.presheaf.stalk (i p)) ∧ ringKrullDim (X.presheaf.stalk (i p)) ≤ 1 := by
  change PrimeSpectrum R at p
  let e₀ : Localization.AtPrime p.asIdeal ≃+* (Spec R).presheaf.stalk p :=
    (StructureSheaf.stalkIso (R : Type) (p : PrimeSpectrum R)).toRingEquiv
  let e := e₀.trans (asIso (i.stalkMap p)).symm.commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e,?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv e]
  exact Ring.krullDimLE_iff (R := Localization.AtPrime p.asIdeal) (n := 1) |>.mp inferInstance

/-- All local rings on the glued normalization are regular of dimension at
most one, including after arbitrary extension of the constant field. -/
theorem model_stalk_regular (x : model L N hN) :
    IsRegularLocalRing ((model L N hN).presheaf.stalk x) ∧
      ringKrullDim ((model L N hN).presheaf.stalk x) ≤ 1 := by
  let a := parameter L N hN
  let h := parameter_transcendental L N hN
  have nz : a ≠ 0 := parameter_ne_zero L N hN
  obtain ⟨p,rfl⟩ | ⟨p,rfl⟩ := OpenDiagram.twoOpen_range (overlapOpen L a nz)
    (reciprocalOpen L a nz) x
  · let : IsDedekindDomain (normalizedLine L a) := chart_dedekind L N hN a h
    exact stalk_of_dedekind_chart (.of (normalizedLine L a)) (firstOpen L a nz) p
  · let : IsDedekindDomain (normalizedLine L a⁻¹) := chart_dedekind L N hN _ fun t ↦ h (IsAlgebraic.inv_iff.mp t)
    exact stalk_of_dedekind_chart (.of (normalizedLine L a⁻¹)) (secondOpen L a nz) p

/-- Geometric regularity at every stalk of every geometric fiber. -/
theorem model_geometricallyRegular :
    geometrically (fun X ↦ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
      (modelToConstants L N hN) := by
  suffices h : geometrically (fun X ↦ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
      (modelToConstants ℚ N hN) from
    MorphismProperty.of_isPullback (model_scalar_square L N hN) h
  intro K _ y Z fst snd pb z
  obtain ⟨φ,rfl⟩ := Spec.map_surjective y
  let : CharZero K := charZero_of_injective_ringHom φ.hom.injective
  have hφ : φ = CommRingCat.ofHom (algebraMap ℚ K) := CommRingCat.hom_ext (Subsingleton.elim _ _)
  rw [hφ] at pb
  let e : model K N hN ≅ Z := modelBaseChange K N hN ≪≫ pb.isoPullback.symm
  let := (model_stalk_regular K N hN (e.inv z)).1
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.inv.stalkMap z)).commRingCatIsoToRingEquiv

theorem chart_not_isField {k F : Type*} [Field k] [Field F] [Algebra k F]
    (a : F) (ha : Transcendental k a) : ¬ IsField (normalizedLine k a) := by
  let e := Polynomial.algEquivOfTranscendental k a ha
  intro h
  have hinj : Function.Injective (algebraMap (line k a) (normalizedLine k a)) :=
    fun x y h ↦ Subtype.ext (congrArg (fun z : normalizedLine k a ↦ z.val) h)
  have hf : IsField (line k a) := isField_of_isIntegral_of_isField hinj h
  exact Polynomial.not_isField k (e.toMulEquiv.isField_congr.mpr hf)

theorem dimension_one_of_dedekind {A : Type*} [CommRing A] [IsDedekindDomain A]
    (hn : ¬ IsField A) : ringKrullDim A = 1 := by
  refine le_antisymm (Ring.krullDimLE_iff (R := A) (n := 1) |>.mp inferInstance) ?_
  have hpos : (0 : WithBot ℕ∞) < ringKrullDim A := by
    apply lt_of_not_ge
    intro hc
    let : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr hc
    exact hn Ring.KrullDimLE.isField_of_isDomain
  exact Order.succ_le_of_lt hpos

local instance (a : field L N hN) : CommRing (normalizedLine L a) := (normalizedLine L a).toCommRing

/-- The normalized affine chart has dimension precisely one. -/
theorem chart_dimension (a : field L N hN) (ha : Transcendental L a) :
    ringKrullDim (normalizedLine L a) = 1 := by
  let := chart_dedekind L N hN a ha
  exact dimension_one_of_dedekind (chart_not_isField a ha)

open TopologicalSpace TopologicalSpace.IrreducibleCloseds in
theorem two_opens_dimension {U V X : Scheme.{0}} (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (h : ∀ x : X, x ∈ Set.range i ∨ x ∈ Set.range j)
    (hu : topologicalKrullDim U = 1) (hv : topologicalKrullDim V = 1) :
    topologicalKrullDim X = 1 := by
  refine le_antisymm ?_ (hu ▸ i.isOpenEmbedding.isInducing.topologicalKrullDim_le)
  rw [topologicalKrullDim,Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro Z
  have aux {T : Scheme.{0}} (f : T ⟶ X) [IsOpenImmersion f]
      (hd : topologicalKrullDim T = 1) (hh : (f ⁻¹' (Z : Set X)).Nonempty) :
      (Order.coheight Z : WithBot ℕ∞) ≤ 1 := by
    let e := orderIsoOfIsOpenEmbedding f f.isOpenEmbedding
    obtain ⟨Y,hY⟩ := e.surjective ⟨Z,hh⟩
    have hy : map f f.continuous Y = Z := congrArg Subtype.val hY
    rw [← hy, f.isOpenEmbedding.coheight_map, ← hd]
    exact Order.coheight_le_krullDim Y
  obtain ⟨x,hx⟩ := Z.isIrreducible'.nonempty
  obtain ⟨y,rfl⟩ | ⟨y,rfl⟩ := h x
  · exact aux i hu ⟨y,hx⟩
  · exact aux j hv ⟨y,hx⟩

/-- The global topological dimension of the proper model is one. -/
theorem model_dimension : topologicalKrullDim (model L N hN) = 1 := by
  let a := parameter L N hN
  let h := parameter_transcendental L N hN
  have nz : a ≠ 0 := parameter_ne_zero L N hN
  apply two_opens_dimension (firstOpen L a nz) (secondOpen L a nz)
    (OpenDiagram.twoOpen_range (overlapOpen L a nz) (reciprocalOpen L a nz))
  · exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans (chart_dimension L N hN a h)
  · exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
      (chart_dimension L N hN a⁻¹ fun t ↦ h (IsAlgebraic.inv_iff.mp t))

end OggCES.J0.NormalizedCharts
