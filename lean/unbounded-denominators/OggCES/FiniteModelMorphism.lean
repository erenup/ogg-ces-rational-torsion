module

public import OggCES.FiniteChartMorphism
public import OggCES.OpenDiagramBaseChange

/-! The finite morphism from the glued Fourier normalization to the two
reciprocal charts of the projective line. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.NormalizedCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section Charts

variable (k : Type) [CommRing k] {F : Type} [Field F] [Algebra k F] (a : F) (ha : a ≠ 0)

private theorem opens_cartesian :
    (mapLine k a) ⁻¹ᵁ (lineOpen k a ha).opensRange = (overlapOpen k a ha).opensRange := by
  let := lineToTorus k a
  let := normalizedAlgebra k a
  let := torus_away k a ha
  let := normalized_away k a ha
  have e₁ : (lineOpen k a ha).opensRange = PrimeSpectrum.basicOpen (coordinate k a) :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range (torus k a) _)
  have e₂ : (overlapOpen k a ha).opensRange = PrimeSpectrum.basicOpen (normalizedCoordinate k a) :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range (normalizedTorus k a) _)
  rw [e₁,e₂]
  rfl

private theorem finite_square : IsPullback (overlapOpen k a ha) (mapTorus k a) (mapLine k a)
    (lineOpen k a ha) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ _ (opens_cartesian k a ha)
  unfold overlapOpen mapLine mapTorus lineOpen
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

private theorem reciprocal_square : IsPullback (reciprocalOpen k a ha) (mapTorus k a) (mapLine k a⁻¹)
    (inverseLineOpen k a ha) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · rw [reciprocalOpen, inverseLineOpen, Category.assoc, (finite_square k a⁻¹ (inv_ne_zero ha)).w,
      ← Category.assoc, ← Category.assoc]
    congr 1
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
  · unfold reciprocalOpen inverseLineOpen
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso]
    exact opens_cartesian k a⁻¹ (inv_ne_zero ha)

private def projectionDiagram : span (overlapOpen k a ha) (reciprocalOpen k a ha) ⟶
    span (lineOpen k a ha) (inverseLineOpen k a ha) :=
  spanHomMk (mapTorus k a) (mapLine k a) (mapLine k a⁻¹) (finite_square k a ha).w (reciprocal_square k a ha).w

private theorem projection_eq_colimit : projection k a ha = colimMap (projectionDiagram k a ha) := by
  apply pushout.hom_ext
  · exact (projection_first k a ha).trans (ι_colimMap (projectionDiagram k a ha) WalkingSpan.left).symm
  · exact (projection_second k a ha).trans (ι_colimMap (projectionDiagram k a ha) WalkingSpan.right).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem projection_finite_of_charts (h₁ : IsFinite (mapLine k a)) (h₂ : IsFinite (mapLine k a⁻¹)) :
    IsFinite (projection k a ha) := by
  rw [projection_eq_colimit]
  let τ := projectionDiagram k a ha
  have hτ : NatTrans.Equifibered τ := by
    intro i j f
    obtain (x | (x | x)) := f
    · simp only [WidePushoutShape.hom_id]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    · exact finite_square k a ha
    · exact reciprocal_square k a ha
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) (Scheme.IsLocallyDirected.openCover
    (span (lineOpen k a ha) (inverseLineOpen k a ha)))
  intro i
  have hi : IsFinite (τ.app i) := by
    rcases i with (_ | _ | _)
    · exact IsZariskiLocalAtTarget.of_isPullback (P := @IsFinite) (finite_square k a ha) h₁
    · exact h₁
    · exact h₂
  let p := (OpenDiagram.chart_pullback τ hτ i).flip
  change IsFinite (pullback.snd (colimMap τ) _)
  erw [← p.isoPullback_inv_snd]
  exact MorphismProperty.comp_mem (@IsFinite) _ _ (MorphismProperty.of_isIso (@IsFinite) _) hi

end Charts

/-- The glued j-projection is finite over the complete two-chart line, at
every positive level and over every characteristic-zero field. -/
theorem model_projection_finite (L : Type) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0) :
    IsFinite (projection L (parameter L N hN) (parameter_transcendental L N hN).ne_zero) :=
  projection_finite_of_charts L _ _ (jProjection_finite L N hN) (inverseProjection_finite L N hN)

end OggCES.J0.NormalizedCharts
