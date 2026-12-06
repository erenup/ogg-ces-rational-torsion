import OggCES.UpstreamHeckeChart
import OggCES.CompactHeckeCorrespondence
import OggCES.ProperNormalizedModel

/-! The divisor norm on the projective normalization from its two Dedekind charts. -/

section
noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve AlgebraicGeometry CompactChart CompactWeil NormalizedCharts GlobalTate IsDedekindDomain
set_option maxHeartbeats 800000
local instance normLevelField (k : Type) [Field k] [CharZero k] (n : ℕ) (h : n ≠ 0) :
    Field (field k n h) := (field k n h).toField
local instance normLevelAlgebra (k : Type) [Field k] [CharZero k] (n : ℕ) (h : n ≠ 0) :
    Algebra k (field k n h) := (field k n h).toSubalgebra.algebra

variable {M N : ℕ} (hm : M ≠ 0) (hn : N ≠ 0)
local notation "Lₘ" => field ℚ M hm
local notation "Lₙ" => field ℚ N hn

attribute [local instance 99999] OggCES.J0.UpstreamModular.instAlgebraSubtypeLaurentSeriesMemIntermediateFieldField
local instance (priority := 999999) canonicalRationalLevel (a : ℕ) (ha : a ≠ 0) :
    Algebra ℚ (field ℚ a ha) := (field ℚ a ha).toSubalgebra.algebra

local notation "Cₘ" => model ℚ M hm
local notation "Cₙ" => model ℚ N hn

def normWeil (i : Lₘ →ₐ[ℚ] Lₙ) (integ : i.toRingHom.IsIntegral) : Weil Cₙ →+ Weil Cₘ :=
  (divisorEquiv (k := ℚ) hm).toAddMonoidHom.comp ((Divisor.pushforwardAlong i integ).comp
    (divisorEquiv (k := ℚ) hn).symm.toAddMonoidHom)

theorem normWeil_single (i : Lₘ →ₐ[ℚ] Lₙ) (integ : i.toRingHom.IsIntegral)
    (v : Place ℚ Lₙ) (n : ℤ) :
    normWeil hm hn i integ (Finsupp.single (center (k := ℚ) hn v) n) =
      Finsupp.single (center (k := ℚ) hm (v.restrictAlong i integ)) (n * v.inertiaDegAlong i integ) := by
  have single_center {Q : ℕ} (h : Q ≠ 0) (w : Place ℚ (field ℚ Q h)) (a : ℤ) :
      divisorEquiv h (Finsupp.single w a) = Finsupp.single (center h w) a :=
    Finsupp.equivMapDomain_single _ _ _
  rw [← single_center hn v]
  change divisorEquiv (k := ℚ) hm (Divisor.pushforwardAlong i integ
    ((divisorEquiv (k := ℚ) hn).symm (divisorEquiv (k := ℚ) hn _))) = _
  rw [AddEquiv.symm_apply_apply,Divisor.pushforwardAlong_single,single_center]

variable (s : Bool)
local notation "Aₘ" => ring s ℚ M hm
local notation "Aₙ" => ring s ℚ N hn

def chartEmbedding {P : ℕ} (h : P ≠ 0) : HeightOneSpectrum (ring s ℚ P h) ↪ closedPoints (model ℚ P h) :=
  ⟨point s ℚ P h, point_injective s ℚ P h⟩

theorem normWeil_chart (i : Lₘ →ₐ[ℚ] Lₙ) (integ : i.toRingHom.IsIntegral)
    (g : Aₘ →+* Aₙ) (fg : g.Finite)
    (square : ∀ a : Aₘ, i (algebraMap Aₘ Lₘ a) = algebraMap Aₙ Lₙ (g a))
    (D : HeightOneSpectrum Aₙ →₀ ℤ) :
    normWeil hm hn i integ (Finsupp.embDomain (chartEmbedding s hn) D) =
      Finsupp.embDomain (chartEmbedding s hm) (CompactForgetful.chartPush g fg D) := by
  let : Algebra Aₘ Aₙ := g.toAlgebra
  let : Module Aₘ Aₙ := g.toAlgebra.toModule
  let : SMul Aₘ Aₙ := g.toAlgebra.toSMul
  let : Module.Finite Aₘ Aₙ := fg
  let : IsScalarTower ℚ Aₘ Aₙ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp [hd,he]
  | single w n =>
    have pos : 0 < Module.finrank ℚ (Aₘ ⧸ (w.under Aₘ).asIdeal) := by
      rw [← chart_degree]
      let := BinaryProj.model_proper ℚ M hm
      exact residueDegree_positive ℚ _ _
    let v := Place.ofHeightOneSpectrum (K := ℚ) (F := Lₙ) w
    rw [Finsupp.embDomain_single]
    change normWeil hm hn i integ (Finsupp.single (point s ℚ N hn w) n) = _
    rw [← chart_center,normWeil_single,chart_restrict i integ square,chart_center,
      chart_inertia i integ square w pos]
    change _ = Finsupp.embDomain (chartEmbedding s hm) (NormPushforward.pushDivisor Aₘ Aₙ (Finsupp.single w n))
    rw [NormPushforward.push_single,Finsupp.embDomain_single,mul_comm]
    rfl


open Classical in
private theorem filter_chartPush {R S : Type} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] (g : R →+* S) (fg : g.Finite) (z : R) (t : S) (hzt : g z = t)
    (D : HeightOneSpectrum S →₀ ℤ) :
    (CompactForgetful.chartPush g fg D).filter (fun v ↦ z ∈ v.asIdeal) =
      CompactForgetful.chartPush g fg (D.filter (fun w ↦ t ∈ w.asIdeal)) := by
  subst t
  classical
  let := g.toAlgebra
  let : Module.Finite R S := fg
  change (NormPushforward.pushDivisor R S D).filter _ = NormPushforward.pushDivisor R S (D.filter _)
  induction D using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add D E hD hE => simp [Finsupp.filter_add,hD,hE]
  | single w n =>
    rw [NormPushforward.push_single]
    by_cases h : g z ∈ w.asIdeal
    · have hv : z ∈ (w.under R).asIdeal := h
      rw [Finsupp.filter_single_of_pos (fun w : HeightOneSpectrum S ↦ g z ∈ w.asIdeal) h, Finsupp.filter_single_of_pos (fun v : HeightOneSpectrum R ↦ z ∈ v.asIdeal) hv,
        NormPushforward.push_single]
    · have hv : z ∉ (w.under R).asIdeal := h
      rw [Finsupp.filter_single_of_neg (fun w : HeightOneSpectrum S ↦ g z ∈ w.asIdeal) h,Finsupp.filter_single_of_neg (fun v : HeightOneSpectrum R ↦ z ∈ v.asIdeal) hv,map_zero]

section Forgetful
variable (h : M ∣ N)
local notation "A" => affineRing ℚ M hm
local notation "B" => affineRing ℚ N hn
local notation "A'" => reciprocalChart ℚ M hm
local notation "B'" => reciprocalChart ℚ N hn

/-- The complete pushforward along the forgetful morphism matches the upstream
place-theoretic norm, on all divisors, including the points over infinity. -/
theorem norm_comparison (D : Weil Cₙ) :
    letI : Fact (M ∣ N) := ⟨h⟩
    normWeil hm hn (CompactForgetful.fieldMap hm hn)
      (RingHom.Finite.to_isIntegral (f := (Forgetful.inclusion hm hn h)) (Forgetful.finite_separable hm hn h).1) D = CompactHecke.push hm hn h D := by
  classical
  let : Fact (M ∣ N) := ⟨h⟩
  let i := CompactForgetful.fieldMap hm hn
  let hi : i.toRingHom.IsIntegral := (RingHom.Finite.to_isIntegral (f := (Forgetful.inclusion hm hn h)) (Forgetful.finite_separable hm hn h).1)
  let g := (Forgetful.affineInclusion hm hn h).toRingHom
  let g' := CompactForgetful.inverseInclusion hm hn
  let fg := (Forgetful.finite_integral hm hn h).1
  let fg' := CompactForgetful.finiteRing hm hn
  let zₘ := normalizedCoordinate ℚ (parameter ℚ M hm)⁻¹
  let zₙ := normalizedCoordinate ℚ (parameter ℚ N hn)⁻¹
  have hz : g' zₘ = zₙ := by
    apply Subtype.ext
    change i (parameter ℚ M hm)⁻¹ = (parameter ℚ N hn)⁻¹
    exact (map_inv₀ i _).trans (congrArg Inv.inv (CompactForgetful.coordinate_compat hm hn))
  let df := restrict ℚ N hn D
  let di := inverseRestrict ℚ N hn D
  have a := normWeil_chart hm hn false i hi g fg (fun _ ↦ rfl) df
  have b := normWeil_chart hm hn true i hi g' fg' (fun _ ↦ rfl) (di.filter (fun w ↦ zₙ ∈ w.asIdeal))
  have f := filter_chartPush (R := ring true ℚ M hm) (S := ring true ℚ N hn) g' fg' zₘ zₙ hz di
  change normWeil hm hn i hi D = _
  conv_lhs => rw [decompose ℚ N hn D,map_add]
  change normWeil hm hn i hi (Finsupp.embDomain (chartEmbedding false hn) df) +
    normWeil hm hn i hi (Finsupp.embDomain (chartEmbedding true hn) (di.filter _)) = _
  erw [a,b,← f]
  rfl

end Forgetful

end OggCES.J0.UpstreamModular
