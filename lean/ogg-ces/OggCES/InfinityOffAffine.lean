import OggCES.CompactWeilDivisors

/-! The rational cusp at q = 0 is outside the finite-j chart. -/

section
noncomputable section

namespace OggCES.J0.CompactWeil

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NormalizedCharts GlobalTate

set_option backward.isDefEq.respectTransparency false in
theorem mixed_points {U V W : Scheme.{0}} (l : W ⟶ U) (r : W ⟶ V)
    [IsOpenImmersion l] [IsOpenImmersion r] (a : U) (b : V)
    (h : pushout.inl l r a = pushout.inr l r b) :
    ∃ w : W, l w = a ∧ r w = b := by
  obtain ⟨t,f,g,w,hu,hv⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span l r)
    (i := WalkingSpan.left) (j := WalkingSpan.right)).mp h
  cases f <;> cases g
  exact ⟨w,hu,hv⟩

variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)

private theorem second_outside {U V W : Scheme.{0}} (l : W ⟶ U) (r : W ⟶ V)
    [IsOpenImmersion l] [IsOpenImmersion r] (b : V) (hb : b ∉ Set.range r) :
    pushout.inr l r b ∉ Set.range (pushout.inl l r) := by
  rintro ⟨a, ha⟩
  obtain ⟨w, _, hw⟩ := mixed_points l r a b ha
  exact hb ⟨w, hw⟩

private theorem outside_finite {F : Type} [Field F] [Algebra k F] (a : F) (ha : a ≠ 0)
    (c : Spec (.of (normalizedLine k a⁻¹))) (hc : normalizedCoordinate k a⁻¹ ∈ c.asIdeal) :
    secondOpen k a ha c ∉ Set.range (firstOpen k a ha) := by
  apply second_outside (overlapOpen k a ha) (reciprocalOpen k a ha) c
  rintro ⟨w, hw⟩
  let q : Spec (.of (normalizedTorus k a⁻¹)) :=
    (Scheme.Spec.mapIso (reciprocalTorusEquiv k a).toCommRingCatIso.op).hom w
  change overlapOpen k a⁻¹ (inv_ne_zero ha) q = c at hw
  have mem : c ∈ (overlapOpen k a⁻¹ (inv_ne_zero ha)).opensRange := ⟨q, hw⟩
  let _ := normalizedAlgebra k a⁻¹
  let _ := normalized_away k a⁻¹ (inv_ne_zero ha)
  have range_eq : (overlapOpen k a⁻¹ (inv_ne_zero ha)).opensRange =
      PrimeSpectrum.basicOpen (normalizedCoordinate k a⁻¹) :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range (normalizedTorus k a⁻¹) _)
  rw [range_eq] at mem
  exact mem hc

theorem infinity_outside : (infinity k N hn).val ∉ Set.range (affineOpen k N hn) := by
  let a := parameter k N hn
  have nz : a ≠ 0 := parameter_ne_zero k N hn
  let c : Spec (.of (normalizedLine k a⁻¹)) :=
    Spec.map (CommRingCat.ofHom (InfinitySection.evaluate k N hn).toRingHom) (IsLocalRing.closedPoint k)
  have hz : normalizedCoordinate k a⁻¹ ∈ c.asIdeal := by
    change PowerSeries.constantCoeff (InfinitySection.taylor k N hn _) ∈ IsLocalRing.maximalIdeal k
    rw [(InfinitySection.taylor_inverse_coordinate k N hn).1]
    exact Ideal.zero_mem _
  rintro ⟨p, hp⟩
  let e := specIso (affineRing k N hn) (normalizedLine k a) (finiteChartEquiv k N hn)
  exact outside_finite k a nz c hz ⟨e.hom p, hp⟩

end OggCES.J0.CompactWeil
