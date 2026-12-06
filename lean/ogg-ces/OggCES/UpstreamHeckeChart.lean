import OggCES.UpstreamDivisorComparison
import OggCES.UpstreamFLT.Def_AlgebraicCurve_PlaceCorrespondence
import OggCES.NormFiberDegree

/-! Comparison of the restricted valuation and residue-degree multiplicity
with the affine norm pushforward, in any finite morphism of Dedekind charts. -/

section

noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
set_option backward.isDefEq.respectTransparency false

variable {k R S K L : Type} [Field k] [CommRing R] [IsDedekindDomain R]
  [CommRing S] [IsDedekindDomain S] [Field K] [Field L]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Module.Finite R S]
  [Algebra k K] [Algebra k L] [Algebra R K] [Algebra S L] [IsScalarTower k R K]
  [IsScalarTower k S L] [IsFractionRing R K] [IsFractionRing S L]
  (i : K →ₐ[k] L) (hi : i.toRingHom.IsIntegral)
  (sq : ∀ x : R, i (algebraMap R K x) = algebraMap S L (algebraMap R S x))

include sq

omit [IsScalarTower k R S] in
/-- Restricting a normalized discrete place contracts its height-one prime. -/
theorem chart_restrict (w : HeightOneSpectrum S) :
    (Place.ofHeightOneSpectrum (K := k) (F := L) w).restrictAlong i hi =
      Place.ofHeightOneSpectrum (K := k) (F := K) (w.under R) := by
  let v := w.under R
  let t := Place.ofHeightOneSpectrum (K := k) (F := L) w
  let b := (t.restrictAlong i hi).toValuationSubring
  apply Place.ext
  change b = (v.valuation K).valuationSubring
  rw [← valuationSubringAtPrime_eq_valuationSubring]
  symm
  apply ValuationSubring.eq_of_le_of_ne_top _ _ (t.restrictAlong i hi).ne_top'
  intro f hf
  rw [valuationSubringAtPrime_eq_valuationSubring] at hf
  obtain ⟨n,d,e⟩ := v.exists_primeCompl_mul_eq_of_integer f hf
  have ud : w.valuation L (i (algebraMap R K d.val)) = 1 := by
    rw [sq,valuation_eq_one_iff_notMem]
    exact d.property
  have val := congrArg (fun z : K ↦ w.valuation L (i z)) e
  simp only [map_mul,ud,mul_one] at val
  change w.valuation L (i f) ≤ 1
  rw [val,sq]
  exact w.valuation_le_one _

/-- The inertia degree used by the global divisor norm is the chart norm weight. -/
theorem chart_inertia (w : HeightOneSpectrum S)
    (pos : 0 < Module.finrank k (R ⧸ (w.under R).asIdeal)) :
    (Place.ofHeightOneSpectrum (K := k) (F := L) w).inertiaDegAlong i hi =
      w.asIdeal.inertiaDeg R := by
  let v := Place.ofHeightOneSpectrum (K := k) (F := L) w
  have mult : (v.restrictAlong i hi).deg * v.inertiaDegAlong i hi = v.deg := by
    let := algebraAlong i
    have := isScalarTower_along i
    have := isIntegral_along i hi
    exact v.deg_restrict_mul_inertiaDeg (F := K)
  change (Place.restrictAlong i hi (Place.ofHeightOneSpectrum w)).deg * _ = _ at mult
  rw [chart_restrict i hi sq w] at mult
  have d₁ := (primeResidueEquiv (k := k) (L := K) (w.under R)).toLinearEquiv.finrank_eq
  have d₂ := (primeResidueEquiv (k := k) (L := L) w).toLinearEquiv.finrank_eq
  change _ = (Place.ofHeightOneSpectrum (K := k) (F := K) (w.under R)).deg at d₁
  change _ = v.deg at d₂
  rw [← d₁,← d₂,CompactWeil.residueDegree_under k R S w] at mult
  exact Nat.eq_of_mul_eq_mul_left pos mult

end OggCES.J0.UpstreamModular
