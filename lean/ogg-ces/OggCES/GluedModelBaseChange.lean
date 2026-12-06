import OggCES.ReciprocalScalarChange
import OggCES.OpenDiagramBaseChange

/-! Scalar extension of the glued normalization of the Fourier modular
equation. The comparison is a cartesian square of schemes. -/

section
noncomputable section

namespace OggCES.J0.NormalizedCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTate FourierGalois
open scoped TensorProduct


section Affine

variable {L A B : Type} [Field L] [CharZero L] [CommRing A] [CommRing B]
  [Algebra ℚ A] [Algebra L B]

def scalarProjection (e : L ⊗[ℚ] A ≃ₐ[L] B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom))

def constantProjection (L B : Type) [CommRing L] [CommRing B] [Algebra L B] :
    Spec (.of B) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L B))

theorem affine_scalar_square (e : L ⊗[ℚ] A ≃ₐ[L] B) :
    IsPullback (scalarProjection e) (constantProjection L B) (constantProjection ℚ A)
      (constantProjection ℚ L) := by
  apply IsPullback.flip
  let i := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫
    (AlgebraicGeometry.pullbackSpecIso ℚ L A).symm
  have hf : i.hom ≫ pullback.fst _ _ = constantProjection L B := by
    change Spec.map _ ≫ (AlgebraicGeometry.pullbackSpecIso ℚ L A).inv ≫ pullback.fst _ _ = _
    rw [AlgebraicGeometry.pullbackSpecIso_inv_fst', ← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext e.commutes)
  have hs : i.hom ≫ pullback.snd _ _ = scalarProjection e := by
    change Spec.map _ ≫ (AlgebraicGeometry.pullbackSpecIso ℚ L A).inv ≫ pullback.snd _ _ = _
    rw [AlgebraicGeometry.pullbackSpecIso_inv_snd, ← Spec.map_comp]
    rfl
  apply IsPullback.of_iso_pullback _ i hf hs
  constructor
  rw [← hf, ← hs, Category.assoc, Category.assoc, pullback.condition]

private theorem scalarProjection_naturality
    {C D : Type} [CommRing C] [CommRing D] [Algebra ℚ C] [Algebra L D]
    (e : L ⊗[ℚ] A ≃ₐ[L] B) (d : L ⊗[ℚ] C ≃ₐ[L] D) (i : A →+* C) (j : B →+* D)
    (sq : ∀ x : A, j (e (1 ⊗ₜ[ℚ] x)) = d (1 ⊗ₜ[ℚ] i x)) :
    Spec.map (CommRingCat.ofHom j) ≫ scalarProjection e =
      scalarProjection d ≫ Spec.map (CommRingCat.ofHom i) := by
  unfold scalarProjection
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext sq))

private theorem spec_map_chain {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (i : A →+* B) (j : B →+* C) :
    Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.map (CommRingCat.ofHom (j.comp i)) := (Spec.map_comp _ _).symm

private theorem constantProjection_of_map {k A B : Type} [CommRing k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (i : A →+* B)
    (h : ∀ c : k, i (algebraMap k A c) = algebraMap k B c) :
    Spec.map (CommRingCat.ofHom i) ≫ constantProjection k A = constantProjection k B := by
  unfold constantProjection
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))

private theorem constantProjection_of_chain {k A B C : Type} [CommRing k] [CommRing A]
    [CommRing B] [CommRing C] [Algebra k A] [Algebra k C] (i : A →+* B) (j : B →+* C)
    (h : ∀ c : k, j (i (algebraMap k A c)) = algebraMap k C c) :
    (Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom i)) ≫ constantProjection k A =
      constantProjection k C := by
  rw [spec_map_chain]
  exact constantProjection_of_map _ h

private theorem scalarProjection_of_chains
    {C D M P : Type} [CommRing C] [CommRing D] [CommRing M] [CommRing P]
    [Algebra ℚ C] [Algebra L D] (e : L ⊗[ℚ] A ≃ₐ[L] B) (d : L ⊗[ℚ] C ≃ₐ[L] D)
    (i : A →+* M) (j : M →+* C) (u : B →+* P) (v : P →+* D)
    (sq : ∀ x : A, v (u (e (1 ⊗ₜ[ℚ] x))) = d (1 ⊗ₜ[ℚ] j (i x))) :
    (Spec.map (CommRingCat.ofHom v) ≫ Spec.map (CommRingCat.ofHom u)) ≫ scalarProjection e =
      scalarProjection d ≫ (Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom i)) := by
  rw [spec_map_chain, spec_map_chain]
  exact scalarProjection_naturality e d (j.comp i) (v.comp u) sq

end Affine

variable (L : Type) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0)

local instance (priority := 2000) baseOnField : Algebra L (field L N hN) := (field L N hN).toSubalgebra.algebra

attribute [local instance 3000] FiniteNormalizationBaseChange.constantsOnK

abbrev firstChart := normalizedAt L ({parameter L N hN} : Set (field L N hN))

def firstChartScalarEquiv : L ⊗[ℚ] (firstChart ℚ N hN) ≃ₐ[L] firstChart L N hN :=
  letI : IsFractionRing (firstChart ℚ N hN) (field ℚ N hN) := original_fraction N hN
  (chartEquiv L N hN {parameter ℚ N hN}).trans (Subalgebra.equivOfEq _ _ (by
    rw [Set.image_singleton, parameter_change]))

private theorem first_le_overlap {k F : Type} [Field k] [Field F] [Algebra k F] (a : F) :
    normalizedAt k ({a} : Set F) ≤ normalizedAt k ({a, a⁻¹} : Set F) := by
  let := lineToTorus k a
  let := torusTower k a
  intro x hx
  change IsIntegral (torus k a) x
  exact (show IsIntegral (line k a) x from hx).tower_top

private theorem inverse_le_overlap {k F : Type} [Field k] [Field F] [Algebra k F] (a : F) :
    normalizedAt k ({a⁻¹} : Set F) ≤ normalizedAt k ({a, a⁻¹} : Set F) := by
  let := lineToTorus k a⁻¹
  let := torusTower k a⁻¹
  intro x hx
  change IsIntegral (torus k a) x
  rw [← torus_inv k a]
  exact (show IsIntegral (line k a⁻¹) x from hx).tower_top

private theorem subalgebra_projection_square
    {L K E : Type} [Field L] [CharZero L] [Field K] [Field E] [Algebra ℚ K] [Algebra L E]
    {A C : Subalgebra ℚ K} {B D : Subalgebra L E} (i : A ≤ C) (j : B ≤ D)
    (e : L ⊗[ℚ] A ≃ₐ[L] B) (t : L ⊗[ℚ] C ≃ₐ[L] D) (f : K → E)
    (he : ∀ x, (e ((1 : L) ⊗ₜ[ℚ] x)).val = f x.val)
    (ht : ∀ x, (t ((1 : L) ⊗ₜ[ℚ] x)).val = f x.val) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion j).toRingHom) ≫ scalarProjection e =
      scalarProjection t ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion i).toRingHom) := by
  exact scalarProjection_naturality e t (Subalgebra.inclusion i).toRingHom
    (Subalgebra.inclusion j).toRingHom
    (fun x ↦ Subtype.ext ((he x).trans (ht (Subalgebra.inclusion i x)).symm))

private theorem overlapOpen_eq_spec_inclusion {k F : Type} [Field k] [Field F] [Algebra k F]
    (a : F) (ha : a ≠ 0) :
    overlapOpen k a ha =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (first_le_overlap (k := k) a)).toRingHom) := by
  unfold overlapOpen
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ Subtype.ext rfl))

private theorem spec_equiv_after_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (i : A →+* B) (e : B ≃+* C) (j : A →+* C) (h : ∀ x, e (i x) = j x) :
    (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.map (CommRingCat.ofHom j) := by
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom i) = _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))

private def inverseRestriction {k F : Type} [Field k] [Field F] [Algebra k F] (a : F) :
    normalizedLine k a⁻¹ →+* normalizedTorus k a :=
  letI := normalizedAlgebra k a⁻¹
  (reciprocalTorusEquiv k a).toRingHom.comp (algebraMap (normalizedLine k a⁻¹) (normalizedTorus k a⁻¹))

private theorem reciprocalOpen_eq_spec {k F : Type} [Field k] [Field F] [Algebra k F] (a : F) (ha : a ≠ 0) :
    reciprocalOpen k a ha = Spec.map (CommRingCat.ofHom (inverseRestriction (k := k) a)) := by
  let := normalizedAlgebra k a⁻¹
  exact spec_equiv_after_map (A := ↑(normalizedLine k a⁻¹)) (B := ↑(normalizedTorus k a⁻¹))
    (C := ↑(normalizedTorus k a)) (algebraMap (normalizedLine k a⁻¹) (normalizedTorus k a⁻¹))
    (reciprocalTorusEquiv k a) (inverseRestriction (k := k) a) (fun x ↦ rfl)

private theorem reciprocalTorusEquiv_val {k F : Type} [Field k] [Field F] [Algebra k F]
    (a : F) (x : normalizedTorus k a⁻¹) : (reciprocalTorusEquiv k a x).val = x.val := by
  unfold reciprocalTorusEquiv
  exact RingEquiv.coe_subringCongr_apply (s := (normalizedTorus k a⁻¹).toSubring)
    (t := (normalizedTorus k a).toSubring) _ x

private theorem restricted_algebra_val {K L F : Type} [CommRing K] [CommRing L] [Field F]
    [Algebra K F] [Algebra L F] (S : Subalgebra K F) (T : Subalgebra L F)
    (h : ∀ x : S, x.val ∈ T) (x : S) :
    let i := (S.toSubring.subtype.codRestrict T h).toAlgebra
    (@algebraMap S T _ _ i x).val = x.val := rfl

private theorem normalized_map_val {k F : Type} [Field k] [Field F] [Algebra k F]
    (a : F) (x : normalizedLine k a) :
    (@algebraMap (normalizedLine k a) (normalizedTorus k a) _ _ (normalizedAlgebra k a) x).val = x.val := by
  let := lineToTorus k a
  let := torusTower k a
  exact restricted_algebra_val (normalizedLine k a) (normalizedTorus k a) (fun x ↦ x.property.tower_top) x

private theorem inverseRestriction_val {k F : Type} [Field k] [Field F] [Algebra k F]
    (a : F) (x : normalizedLine k a⁻¹) : (inverseRestriction (k := k) a x).val = x.val := by
  let := normalizedAlgebra k a⁻¹
  exact (reciprocalTorusEquiv_val a (algebraMap (normalizedLine k a⁻¹) (normalizedTorus k a⁻¹) x)).trans
    (normalized_map_val a⁻¹ x)

private theorem eq_inclusion_of_val {k F : Type} [Field k] [Field F] [Algebra k F] {S T : Subalgebra k F}
    (h : S ≤ T) (i : S →+* T) (hi : ∀ x, (i x).val = x.val) : i = (Subalgebra.inclusion h).toRingHom :=
  RingHom.ext fun x ↦ Subtype.ext (hi x)

private theorem inverseRestriction_eq_inclusion {k F : Type} [Field k] [Field F] [Algebra k F] (a : F) :
    inverseRestriction (k := k) a = (Subalgebra.inclusion (inverse_le_overlap (k := k) a)).toRingHom :=
  eq_inclusion_of_val (inverse_le_overlap (k := k) a) (inverseRestriction (k := k) a) (inverseRestriction_val a)

private theorem reciprocalOpen_eq_spec_inclusion {k F : Type} [Field k] [Field F] [Algebra k F]
    (a : F) (ha : a ≠ 0) :
    reciprocalOpen k a ha =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (inverse_le_overlap (k := k) a)).toRingHom) := by
  exact (reciprocalOpen_eq_spec a ha).trans
    (congrArg (fun f : normalizedLine k a⁻¹ →+* normalizedTorus k a ↦ Spec.map (CommRingCat.ofHom f))
      (inverseRestriction_eq_inclusion a))

private theorem finite_chart_natural {L K E : Type} [Field L] [CharZero L] [Field K] [Field E]
    [Algebra ℚ K] [Algebra L E] (a : K) (b : E) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : L ⊗[ℚ] (normalizedAt ℚ ({a} : Set K)) ≃ₐ[L] normalizedAt L ({b} : Set E))
    (t : L ⊗[ℚ] (normalizedAt ℚ ({a, a⁻¹} : Set K)) ≃ₐ[L] normalizedAt L ({b, b⁻¹} : Set E))
    (f : K → E) (he : ∀ x, (e ((1 : L) ⊗ₜ[ℚ] x)).val = f x.val)
    (ht : ∀ x, (t ((1 : L) ⊗ₜ[ℚ] x)).val = f x.val) :
    overlapOpen L b hb ≫ scalarProjection e = scalarProjection t ≫ overlapOpen ℚ a ha := by
  rw [overlapOpen_eq_spec_inclusion, overlapOpen_eq_spec_inclusion]
  exact subalgebra_projection_square (first_le_overlap (k := ℚ) a)
    (first_le_overlap (k := L) b) e t f he ht

private theorem inverse_chart_natural {L K E : Type} [Field L] [CharZero L] [Field K] [Field E]
    [Algebra ℚ K] [Algebra L E] (a : K) (b : E) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : L ⊗[ℚ] (normalizedAt ℚ ({a⁻¹} : Set K)) ≃ₐ[L] normalizedAt L ({b⁻¹} : Set E))
    (t : L ⊗[ℚ] (normalizedAt ℚ ({a, a⁻¹} : Set K)) ≃ₐ[L] normalizedAt L ({b, b⁻¹} : Set E))
    (f : K → E) (he : ∀ x, (e ((1 : L) ⊗ₜ[ℚ] x)).val = f x.val)
    (ht : ∀ x, (t ((1 : L) ⊗ₜ[ℚ] x)).val = f x.val) :
    reciprocalOpen L b hb ≫ scalarProjection e = scalarProjection t ≫ reciprocalOpen ℚ a ha := by
  rw [reciprocalOpen_eq_spec_inclusion, reciprocalOpen_eq_spec_inclusion]
  exact subalgebra_projection_square (inverse_le_overlap (k := ℚ) a)
    (inverse_le_overlap (k := L) b) e t f he ht

private theorem first_scalar_pure (x : firstChart ℚ N hN) :
    (firstChartScalarEquiv L N hN ((1 : L) ⊗ₜ[ℚ] x)).val =
      algebraMap L (field L N hN) 1 * rationalInclusion L N hN x.val :=
  chartMap_pure L N hN (firstChart ℚ N hN) 1 x

private theorem reciprocal_scalar_pure (x : reciprocalChart ℚ N hN) :
    (reciprocalChartEquiv L N hN ((1 : L) ⊗ₜ[ℚ] x)).val =
      algebraMap L (field L N hN) 1 * rationalInclusion L N hN x.val :=
  chartMap_pure L N hN (reciprocalChart ℚ N hN) 1 x

private theorem intersection_scalar_pure (x : intersectionChart ℚ N hN) :
    (intersectionChartEquiv L N hN ((1 : L) ⊗ₜ[ℚ] x)).val =
      algebraMap L (field L N hN) 1 * rationalInclusion L N hN x.val :=
  chartMap_pure L N hN (intersectionChart ℚ N hN) 1 x

abbrev chartDiagram : WalkingSpan ⥤ Scheme.{0} :=
  span (overlapOpen L (parameter L N hN) (parameter_ne_zero L N hN))
    (reciprocalOpen L (parameter L N hN) (parameter_ne_zero L N hN))

/-- The maps to the field of constants form a cocone on the affine charts. -/
def constantCocone : Cocone (chartDiagram L N hN) where
  pt := Spec (.of L)
  ι := spanHomMk (constantProjection L (intersectionChart L N hN)) (constantProjection L (firstChart L N hN))
    (constantProjection L (reciprocalChart L N hN)) (by
      change overlapOpen L (parameter L N hN) (parameter_ne_zero L N hN) ≫ _ = _ ≫ 𝟙 _
      erw [Category.comp_id]
      apply constantProjection_of_map
      intro c
      exact Subtype.ext rfl) (by
      change reciprocalOpen L (parameter L N hN) (parameter_ne_zero L N hN) ≫ _ = _ ≫ 𝟙 _
      erw [Category.comp_id]
      apply constantProjection_of_chain
      intro c
      exact Subtype.ext rfl)

def modelToConstants : model L N hN ⟶ Spec (.of L) := colimit.desc _ (constantCocone L N hN)

private def intersectionProjection :
    (chartDiagram L N hN).obj .zero ⟶ (chartDiagram ℚ N hN).obj .zero :=
  scalarProjection (A := ↑(intersectionChart ℚ N hN)) (B := ↑(intersectionChart L N hN))
    (intersectionChartEquiv L N hN)

private def firstProjection :
    (chartDiagram L N hN).obj .left ⟶ (chartDiagram ℚ N hN).obj .left :=
  scalarProjection (A := ↑(firstChart ℚ N hN)) (B := ↑(firstChart L N hN))
    (firstChartScalarEquiv L N hN)

private def reciprocalProjection :
    (chartDiagram L N hN).obj .right ⟶ (chartDiagram ℚ N hN).obj .right :=
  scalarProjection (A := ↑(reciprocalChart ℚ N hN)) (B := ↑(reciprocalChart L N hN))
    (reciprocalChartEquiv L N hN)

private theorem first_projection_natural :
    (chartDiagram L N hN).map WalkingSpan.Hom.fst ≫ firstProjection L N hN =
      intersectionProjection L N hN ≫ (chartDiagram ℚ N hN).map WalkingSpan.Hom.fst :=
  finite_chart_natural (parameter ℚ N hN) (parameter L N hN)
    (parameter_ne_zero ℚ N hN) (parameter_ne_zero L N hN)
    (firstChartScalarEquiv L N hN) (intersectionChartEquiv L N hN)
    (fun x ↦ algebraMap L (field L N hN) 1 * rationalInclusion L N hN x)
    (first_scalar_pure L N hN) (intersection_scalar_pure L N hN)

private theorem reciprocal_projection_natural :
    (chartDiagram L N hN).map WalkingSpan.Hom.snd ≫ reciprocalProjection L N hN =
      intersectionProjection L N hN ≫ (chartDiagram ℚ N hN).map WalkingSpan.Hom.snd :=
  inverse_chart_natural (parameter ℚ N hN) (parameter L N hN)
    (parameter_ne_zero ℚ N hN) (parameter_ne_zero L N hN)
    (reciprocalChartEquiv L N hN) (intersectionChartEquiv L N hN)
    (fun x ↦ algebraMap L (field L N hN) 1 * rationalInclusion L N hN x)
    (reciprocal_scalar_pure L N hN) (intersection_scalar_pure L N hN)

/-- Coefficient extension on both normalizations and their common open. -/
def changeDiagram : chartDiagram L N hN ⟶ chartDiagram ℚ N hN :=
  spanHomMk (intersectionProjection L N hN) (firstProjection L N hN) (reciprocalProjection L N hN)
    (first_projection_natural L N hN) (reciprocal_projection_natural L N hN)

def modelToRational : model L N hN ⟶ model ℚ N hN := colimMap (changeDiagram L N hN)

private theorem pullback_on_span {X Y : WalkingSpan ⥤ Scheme.{0}} (u : X ⟶ Y)
    (s : Cocone X) (t : Cocone Y) (f : s.pt ⟶ t.pt)
    (z : IsPullback (u.app .zero) (s.ι.app .zero) (t.ι.app .zero) f)
    (l : IsPullback (u.app .left) (s.ι.app .left) (t.ι.app .left) f)
    (r : IsPullback (u.app .right) (s.ι.app .right) (t.ι.app .right) f) :
    ∀ i, IsPullback (u.app i) (s.ι.app i) (t.ι.app i) f := by
  rintro (_ | _ | _)
  exacts [z, l, r]

/-- The complete two-chart model over L is the fiber product of the model
over the rationals with Spec L. -/
theorem model_scalar_square : IsPullback (modelToRational L N hN) (modelToConstants L N hN)
    (modelToConstants ℚ N hN) (constantProjection ℚ L) := by
  apply OpenDiagram.glued_pullback (changeDiagram L N hN)
  intro i
  change IsPullback _ (colimit.ι _ i ≫ colimit.desc _ _) (colimit.ι _ i ≫ colimit.desc _ _) _
  rw [colimit.ι_desc, colimit.ι_desc]
  exact pullback_on_span (changeDiagram L N hN) (constantCocone L N hN) (constantCocone ℚ N hN)
    (constantProjection ℚ L) (affine_scalar_square (intersectionChartEquiv L N hN))
    (affine_scalar_square (firstChartScalarEquiv L N hN)) (affine_scalar_square (reciprocalChartEquiv L N hN)) i

def modelBaseChange : model L N hN ≅ pullback (modelToConstants ℚ N hN) (constantProjection ℚ L) :=
  (model_scalar_square L N hN).isoPullback

end OggCES.J0.NormalizedCharts
