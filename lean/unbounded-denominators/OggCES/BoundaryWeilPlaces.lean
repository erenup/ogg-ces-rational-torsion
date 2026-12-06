module

public import OggCES.AffineResidueComparison

/-! The closed points in the complement of the finite chart form exactly
the height-one primes over 1/j = 0 in the reciprocal normalization. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CompactWeil

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NormalizedCharts GlobalTate
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "K" => field k N hn
local notation "a" => parameter k N hn
local notation "ha" => Transcendental.ne_zero (parameter_transcendental k N hn)
local notation "S" => reciprocalChart k N hn
local notation "C" => model k N hn

def inverseOpen : Spec (.of S) ⟶ C := secondOpen k a ha
instance : IsOpenImmersion (inverseOpen k N hn) := inferInstanceAs (IsOpenImmersion (secondOpen k a ha))
local notation "j₂" => inverseOpen k N hn
local instance : Algebra k K := (field k N hn).toSubalgebra.algebra
local instance : IsDedekindDomain S := chart_dedekind k N hn _ fun h ↦
  parameter_transcendental k N hn (IsAlgebraic.inv_iff.mp h)

theorem inverse_chart_range (p : Spec (.of S)) :
    j₂ p ∈ Set.range (affineOpen k N hn) ↔ normalizedCoordinate k a⁻¹ ∉ p.asIdeal := by
  let : CommRing (normalizedTorus k a) := (normalizedTorus k a).toCommRing
  let : CommRing (normalizedTorus k a⁻¹) := (normalizedTorus k a⁻¹).toCommRing
  let l := overlapOpen k a ha
  let r := reciprocalOpen k a ha
  let e := specIso (affineRing k N hn) (normalizedLine k a) (finiteChartEquiv k N hn)
  have h : j₂ p ∈ Set.range (affineOpen k N hn) ↔ p ∈ Set.range r := by
    constructor
    · rintro ⟨q,hq⟩
      obtain ⟨t,_,ht⟩ := mixed_points l r (e.hom q) p hq
      exact ⟨t,ht⟩
    · rintro ⟨t,rfl⟩
      refine ⟨e.inv (l t),?_⟩
      change firstOpen k a ha (e.hom (e.inv (l t))) = j₂ (r t)
      rw [← Scheme.Hom.comp_apply e.inv e.hom,e.inv_hom_id]
      exact congrArg (fun g : Spec (.of (normalizedTorus k a)) ⟶ C ↦ g t) (pushout.condition (f := l) (g := r))
  rw [h]
  let e' := Scheme.Spec.mapIso (reciprocalTorusEquiv k a).toCommRingCatIso.op
  have eqr : Set.range r = Set.range (overlapOpen k a⁻¹ (inv_ne_zero ha)) := by
    apply Set.ext
    intro q
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨e'.hom u,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨e'.inv u,?_⟩
      change overlapOpen k a⁻¹ (inv_ne_zero ha) (e'.hom (e'.inv u)) = _
      rw [← Scheme.Hom.comp_apply e'.inv e'.hom,e'.inv_hom_id]
      rfl
  rw [eqr]
  let : Algebra (normalizedLine k a⁻¹) (normalizedTorus k a⁻¹) := normalizedAlgebra k a⁻¹
  let := normalized_away k a⁻¹ (inv_ne_zero ha)
  change p ∈ Set.range (PrimeSpectrum.comap (algebraMap (normalizedLine k a⁻¹) (normalizedTorus k a⁻¹))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range _ (normalizedCoordinate k a⁻¹)]
  rfl

def inversePoint : HeightOneSpectrum S ↪ closedPoints C where
  toFun v :=
    let p : Spec (.of S) := ⟨v.asIdeal,v.isPrime⟩
    ⟨j₂ p,by
      let := BinaryProj.model_proper k N hn
      let : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace (modelToConstants k N hn)
      change p ∈ (j₂) ⁻¹' closedPoints C
      rw [(j₂).isOpenEmbedding.preimage_closedPoints]
      exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr v.isMaximal⟩
  inj' := by
    intro v w h
    exact HeightOneSpectrum.ext (congrArg (fun p : PrimeSpectrum S ↦ p.asIdeal)
      ((j₂).isOpenEmbedding.injective (congrArg Subtype.val h)))

theorem boundary_iff (v : HeightOneSpectrum S) :
    (inversePoint k N hn v).val ∉ Set.range (affineOpen k N hn) ↔
      normalizedCoordinate k a⁻¹ ∈ v.asIdeal := by
  classical
  exact (not_congr (inverse_chart_range k N hn (⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum S))).trans not_not

set_option backward.isDefEq.respectTransparency false in
theorem exists_inversePoint (x : closedPoints C) (hx : x.val ∉ Set.range (affineOpen k N hn)) :
    ∃ v : HeightOneSpectrum S, inversePoint k N hn v = x := by
  let l := overlapOpen k a ha
  let r := reciprocalOpen k a ha
  let e := specIso (affineRing k N hn) (normalizedLine k a) (finiteChartEquiv k N hn)
  obtain ⟨p,hp⟩ | ⟨p,hp⟩ := OpenDiagram.twoOpen_range l r x.val
  · refine (hx ⟨e.inv p,?_⟩).elim
    change firstOpen k a ha (e.hom (e.inv p)) = _
    rw [← Scheme.Hom.comp_apply e.inv e.hom,e.inv_hom_id]
    exact hp
  · change PrimeSpectrum S at p
    change j₂ p = x.val at hp
    have cl : p ∈ closedPoints (Spec (.of S)) := preimage_closedPoints_subset
      (j₂).isOpenEmbedding.injective (j₂).continuous (show j₂ p ∈ closedPoints C by rw [hp]; exact x.property)
    have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp cl
    have nf : ¬ IsField S := chart_not_isField a⁻¹ fun t ↦ parameter_transcendental k N hn (IsAlgebraic.inv_iff.mp t)
    exact ⟨⟨p.asIdeal,p.isPrime,fun h ↦ nf (Ring.isField_iff_maximal_bot.mpr (h ▸ hm))⟩,Subtype.ext hp⟩

set_option backward.isDefEq.respectTransparency false in
theorem inversePoint_degree (v : HeightOneSpectrum S) :
    residueDegree (modelToConstants k N hn) (inversePoint k N hn v).val =
      Module.finrank k (S ⧸ v.asIdeal) := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  apply residueDegree_on_chart k _ S (j₂) _ (⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum S)
  exact colimit.ι_desc (constantCocone k N hn) WalkingSpan.right

end OggCES.J0.CompactWeil
