import OggCES.TensorChartPlaces
import OggCES.AlgebraicChartConjugacy
import OggCES.CuspNormalizedDescent

/-! Constant extension and exact orders on both affine charts of the
proper normalized modular-function curve. -/

section
noncomputable section
namespace OggCES.J0.CompactChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NormalizedCharts GlobalTate PlaneNormalization
  NormalizedScalarChange FourierGalois IsDedekindDomain CompactWeil
open scoped Polynomial TensorProduct
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable PlaneNormalization.baseTower
set_option backward.isDefEq.respectTransparency false
variable (s : Bool) (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "F" => field k N hn
local instance : Algebra k F := (field k N hn).toSubalgebra.algebra

/-- Both normalized chart rings as subalgebras in the same Fourier field.
False indexes the finite j chart and true indexes the reciprocal chart. -/
abbrev ring : Subalgebra k F := if s then reciprocalChart k N hn else regular k N hn

local notation "Aₛ" => ring s k N hn
instance dedekind : IsDedekindDomain Aₛ := by
  cases s
  · exact inferInstanceAs (IsDedekindDomain (affineRing k N hn))
  · exact chart_dedekind k N hn _ fun h ↦ parameter_transcendental k N hn (IsAlgebraic.inv_iff.mp h)

instance fraction : IsFractionRing Aₛ F := by
  cases s
  · exact inferInstanceAs (IsFractionRing (affineRing k N hn) F)
  · exact reciprocal_fraction_all k N hn

def point : HeightOneSpectrum Aₛ → closedPoints (model k N hn) := by
  cases s
  · exact fun v ↦ finitePoint k N hn v
  · exact fun v ↦ inversePoint k N hn v

theorem principal_order (f : Fˣ) (v : HeightOneSpectrum Aₛ) :
    fourierPrincipal k N hn (Additive.ofMul f) (point s k N hn v) = -WithZero.log (v.valuation F f.val) := by
  cases s
  · exact fourierPrincipal_finite k N hn f v
  · exact fourierPrincipal_inverse k N hn f v

theorem cover (x : closedPoints (model k N hn)) :
    ∃ t : Bool, ∃ w : HeightOneSpectrum (ring t k N hn), point t k N hn w = x := by
  by_cases h : x.val ∈ Set.range (affineOpen k N hn)
  · obtain ⟨v,hv⟩ := (in_finite_chart_iff k N hn x).mpr h
    exact ⟨false,v,hv⟩
  · obtain ⟨v,hv⟩ := exists_inversePoint k N hn x h
    exact ⟨true,v,hv⟩

local notation "Bₛ" => ring s ℚ N hn
def scalar : k ⊗[ℚ] Bₛ ≃ₐ[k] Aₛ := by
  cases s
  · exact normalizationEquiv k N hn
  · exact reciprocalChartEquiv k N hn

instance baseAlgebra : Algebra Bₛ Aₛ := (TensorChartPlaces.inclusion k Bₛ Aₛ (scalar s k N hn)).toAlgebra

theorem inclusion_field (b : Bₛ) :
    (algebraMap Bₛ Aₛ b).val = rationalInclusion k N hn b.val := by
  cases s
  · change (tensorInclusion k N hn ((1 : k) ⊗ₜ[ℚ] b)).val = _
    erw [tensorInclusion_pure,one_smul]
    rfl
  · exact InfinitySection.extend_field k N hn b

set_option backward.isDefEq.respectTransparency true in
private theorem finiteType : Algebra.FiniteType ℚ Bₛ := by
  cases s
  · let : Algebra ℚ[X] (ring false ℚ N hn) := (affineRing ℚ N hn).algebra
    let : IsScalarTower ℚ ℚ[X] (ring false ℚ N hn) :=
      IsScalarTower.of_algebraMap_eq (fun c ↦ Subtype.ext (polynomialBase_C ℚ N hn c).symm)
    let : Module.Finite ℚ[X] (ring false ℚ N hn) := by
      change Module.Finite ℚ[X] (affineRing ℚ N hn)
      infer_instance
    exact Algebra.FiniteType.trans (S := ℚ[X]) (R := ℚ) (A := ring false ℚ N hn) inferInstance inferInstance
  · let : Algebra ℚ[X] (ring true ℚ N hn) := ReciprocalNormDegree.invRingAlg ℚ N hn
    let : Module.Finite ℚ[X] (ring true ℚ N hn) := ReciprocalNormDegree.invFiniteRing ℚ N hn
    let : IsScalarTower ℚ ℚ[X] (ring true ℚ N hn) := ReciprocalNormDegree.invConstantTower ℚ N hn
    exact Algebra.FiniteType.trans (S := ℚ[X]) (R := ℚ) (A := ring true ℚ N hn) inferInstance inferInstance

local notation "K" => field ℚ N hn
local instance fieldAlgebra : Algebra K F := (rationalInclusion k N hn).toAlgebra
local instance baseToField : Algebra Bₛ F := ((rationalInclusion k N hn).comp (algebraMap Bₛ K)).toAlgebra
local instance baseFractionTower : IsScalarTower Bₛ K F :=
  IsScalarTower.of_algebraMap_eq' (R := ↑Bₛ) (S := ↑K) (A := ↑F) rfl
private theorem chartFractionTower : @IsScalarTower Bₛ Aₛ F
    (baseAlgebra s k N hn).toSMul (inferInstance : Algebra Aₛ F).toSMul
    (baseToField s k N hn).toSMul :=
  @IsScalarTower.of_algebraMap_eq Bₛ Aₛ F _ _ _ (baseAlgebra s k N hn) _
    (baseToField s k N hn) fun b ↦ (inclusion_field s k N hn b).symm

instance integral [Algebra.IsIntegral ℚ k] : Algebra.IsIntegral Bₛ Aₛ := TensorChartPlaces.integral k Bₛ Aₛ (scalar s k N hn) rfl

theorem exists_above [Algebra.IsIntegral ℚ k] (v : HeightOneSpectrum Bₛ) :
    ∃ w : HeightOneSpectrum Aₛ, w.asIdeal.LiesOver v.asIdeal :=
  TensorChartPlaces.exists_above k Bₛ Aₛ (scalar s k N hn) rfl v

theorem valuation_base (v : HeightOneSpectrum Bₛ) (w : HeightOneSpectrum Aₛ)
    (overV : w.asIdeal.LiesOver v.asIdeal) (f : K) :
    w.valuation F (rationalInclusion k N hn f) = v.valuation K f := by
  let := finiteType s N hn
  let := overV
  exact @AlgebraicChartConjugacy.unramified_valuation Bₛ Aₛ K F _ (dedekind s ℚ N hn)
    _ (dedekind s k N hn) _ _ _ (fraction s ℚ N hn) _ (fraction s k N hn)
    (baseAlgebra s k N hn) (fieldAlgebra k N hn) (baseToField s k N hn)
    (chartFractionTower s k N hn) (baseFractionTower s k N hn) v w overV
    (TensorChartPlaces.unramified k Bₛ Aₛ (scalar s k N hn) rfl v w) f

section Geometric
local notation "E" => field Constants N hn
local notation "G" => ring s Constants N hn

theorem conjugate_order (σ : Gal(E/K)) (w : HeightOneSpectrum G) (x : Eˣ)
    (d : Weil (model ℚ N hn))
    (hd : ∀ (v : HeightOneSpectrum Bₛ) (z : HeightOneSpectrum G), z.asIdeal.LiesOver v.asIdeal →
      -WithZero.log (z.valuation E x.val) = d (point s ℚ N hn v)) :
    -WithZero.log (w.valuation E (σ x.val)) = -WithZero.log (w.valuation E x.val) := by
  let gal : IsGalois K E := isGalois_constants N hn
  exact @AlgebraicChartConjugacy.valuation_conjugates Bₛ G K E _ (dedekind s ℚ N hn)
    _ (dedekind s Constants N hn) _ _ _ (fraction s ℚ N hn) _ (fraction s Constants N hn)
    (baseAlgebra s Constants N hn) (fieldAlgebra Constants N hn) (baseToField s Constants N hn)
    (chartFractionTower s Constants N hn) (baseFractionTower s Constants N hn)
    gal.to_normal.toIsAlgebraic (integral s Constants N hn) σ w x _ hd

end Geometric

end OggCES.J0.CompactChart
