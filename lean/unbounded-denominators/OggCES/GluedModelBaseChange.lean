module

public import OggCES.ReciprocalScalarChange
public import OggCES.OpenDiagramBaseChange

/-! Scalar extension of the glued normalization of the Fourier modular
equation. The comparison is a cartesian square of schemes. -/

@[expose] public section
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

end Affine

variable (L : Type) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0)

local instance baseOnField : Algebra L (field L N hN) := (field L N hN).toSubalgebra.algebra

abbrev firstChart := normalizedAt L ({parameter L N hN} : Set (field L N hN))

def firstChartScalarEquiv : L ⊗[ℚ] (firstChart ℚ N hN) ≃ₐ[L] firstChart L N hN :=
  letI : IsFractionRing (firstChart ℚ N hN) (field ℚ N hN) := original_fraction N hN
  (chartEquiv L N hN {parameter ℚ N hN}).trans (Subalgebra.equivOfEq _ _ (by
    rw [Set.image_singleton, parameter_change]))

abbrev chartDiagram : WalkingSpan ⥤ Scheme.{0} :=
  span (overlapOpen L (parameter L N hN) (parameter_transcendental L N hN).ne_zero)
    (reciprocalOpen L (parameter L N hN) (parameter_transcendental L N hN).ne_zero)

private theorem reciprocalSpec :
    reciprocalOpen L (parameter L N hN) (parameter_transcendental L N hN).ne_zero =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (reciprocal_le_intersection L N hN)).toRingHom) := by
  change Spec.map _ ≫ Spec.map _ = _
  erw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)

/-- The maps to the field of constants form a cocone on the affine charts. -/
def constantCocone : Cocone (chartDiagram L N hN) where
  pt := Spec (.of L)
  ι := spanHomMk (constantProjection L (intersectionChart L N hN)) (constantProjection L (firstChart L N hN))
    (constantProjection L (reciprocalChart L N hN)) (by
      change Spec.map _ ≫ Spec.map _ = _ ≫ 𝟙 _
      erw [Category.comp_id, ← Spec.map_comp]
      rfl) (by
      change reciprocalOpen L (parameter L N hN) (parameter_transcendental L N hN).ne_zero ≫ _ = _ ≫ 𝟙 _
      erw [reciprocalSpec, Category.comp_id]
      change Spec.map _ ≫ Spec.map _ = _
      erw [← Spec.map_comp]
      rfl)

def modelToConstants : model L N hN ⟶ Spec (.of L) := colimit.desc _ (constantCocone L N hN)

/-- Coefficient extension on both normalizations and their common open. -/
def changeDiagram : chartDiagram L N hN ⟶ chartDiagram ℚ N hN :=
  spanHomMk (scalarProjection (A := ↑(intersectionChart ℚ N hN)) (B := ↑(intersectionChart L N hN)) (intersectionChartEquiv L N hN)) (scalarProjection (A := ↑(firstChart ℚ N hN)) (B := ↑(firstChart L N hN)) (firstChartScalarEquiv L N hN))
    (scalarProjection (A := ↑(reciprocalChart ℚ N hN)) (B := ↑(reciprocalChart L N hN)) (reciprocalChartEquiv L N hN)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      erw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      apply Subtype.ext
      rfl) (by
      simp only [chartDiagram, span_map_snd]
      erw [reciprocalSpec L N hN, reciprocalSpec ℚ N hN]
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      erw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      apply Subtype.ext
      rfl)

def modelToRational : model L N hN ⟶ model ℚ N hN := colimMap (changeDiagram L N hN)

/-- The complete two-chart model over L is the fiber product of the model
over the rationals with Spec L. -/
theorem model_scalar_square : IsPullback (modelToRational L N hN) (modelToConstants L N hN)
    (modelToConstants ℚ N hN) (constantProjection ℚ L) := by
  apply OpenDiagram.glued_pullback (changeDiagram L N hN)
  intro i
  change IsPullback _ (colimit.ι _ i ≫ colimit.desc _ _) (colimit.ι _ i ≫ colimit.desc _ _) _
  rw [colimit.ι_desc, colimit.ι_desc]
  rcases i with (_ | _ | _)
  · exact affine_scalar_square (intersectionChartEquiv L N hN)
  · exact affine_scalar_square (firstChartScalarEquiv L N hN)
  · exact affine_scalar_square (reciprocalChartEquiv L N hN)

def modelBaseChange : model L N hN ≅ pullback (modelToConstants ℚ N hN) (constantProjection ℚ L) :=
  (model_scalar_square L N hN).isoPullback

end OggCES.J0.NormalizedCharts
