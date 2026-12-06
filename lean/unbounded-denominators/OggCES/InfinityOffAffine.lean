module

public import OggCES.CompactWeilDivisors

/-! The rational cusp at q = 0 is outside the finite-j chart. -/

@[expose] public section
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

theorem infinity_outside : (infinity k N hn).val ∉ Set.range (affineOpen k N hn) := by
  rintro ⟨p,hp⟩
  let a := parameter k N hn
  let h := parameter_transcendental k N hn
  let c : Spec (.of (normalizedLine k a⁻¹)) :=
    Spec.map (CommRingCat.ofHom (InfinitySection.evaluate k N hn).toRingHom) (IsLocalRing.closedPoint k)
  let e := specIso (affineRing k N hn) (normalizedLine k a) (finiteChartEquiv k N hn)
  change firstOpen k a h.ne_zero (e.hom p) = secondOpen k a h.ne_zero c at hp
  obtain ⟨w,_,hw⟩ := mixed_points (overlapOpen k a h.ne_zero) (reciprocalOpen k a h.ne_zero) _ _ hp
  let : CommRing (normalizedTorus k a) := (normalizedTorus k a).toCommRing
  let : CommRing (normalizedTorus k a⁻¹) := (normalizedTorus k a⁻¹).toCommRing
  let q : Spec (.of (normalizedTorus k a⁻¹)) :=
    (Scheme.Spec.mapIso (reciprocalTorusEquiv k a).toCommRingCatIso.op).hom w
  change overlapOpen k a⁻¹ (inv_ne_zero h.ne_zero) q = c at hw
  let z := normalizedCoordinate k a⁻¹
  have hz : z ∈ c.asIdeal := by
    change InfinitySection.evaluate k N hn z ∈ IsLocalRing.maximalIdeal k
    change PowerSeries.constantCoeff (InfinitySection.taylor k N hn z) ∈ _
    rw [(InfinitySection.taylor_inverse_coordinate k N hn).1]
    exact Ideal.zero_mem _
  rw [← hw] at hz
  let : Algebra (normalizedLine k a⁻¹) (normalizedTorus k a⁻¹) := normalizedAlgebra k a⁻¹
  let := normalized_away k a⁻¹ (inv_ne_zero h.ne_zero)
  have hv : IsUnit (algebraMap (normalizedLine k a⁻¹) (normalizedTorus k a⁻¹) z) :=
    IsLocalization.Away.algebraMap_isUnit z
  exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hz hv)

end OggCES.J0.CompactWeil
