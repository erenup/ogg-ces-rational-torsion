import OggCES.CompactGaloisAction
import OggCES.IntegralClosurePrimeOrbits

/-! Orbits of the absolute Galois action are exactly the fibers of the
structural projection of the compact curve. -/

section
noncomputable section
namespace OggCES.J0.CompactGalois
open AlgebraicGeometry NormalizedCharts GlobalTate CompactWeil CompactChart FourierGalois IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
private theorem abstract_transitive (A B K E : Type) [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Field K] [Field E] [Algebra A K] [IsFractionRing A K] [Algebra B E] [IsFractionRing B E]
    [Algebra A B] [Algebra K E] [Algebra A E] [IsScalarTower A B E] [IsScalarTower A K E]
    [Algebra.IsAlgebraic K E] [Algebra.IsIntegral A B] [IsGalois K E]
    (v w : HeightOneSpectrum B) (h : v.asIdeal.under A = w.asIdeal.under A) :
    ∃ σ : Gal(E/K), HeightOneSpectrum.equivOfRingEquiv (restricted A B K E σ).toRingEquiv v = w := by
  let : IsIntegralClosure B A E := IsIntegralClosure.of_isIntegrallyClosedIn
  obtain ⟨σ,hσ⟩ := IntegralClosurePrimeOrbits.transitive A B K E v.asIdeal w.asIdeal h
  refine ⟨σ,HeightOneSpectrum.ext ?_⟩
  change v.asIdeal.comap (restricted A B K E σ).toRingEquiv.symm = w.asIdeal
  rw [Ideal.comap_symm]
  exact hσ

variable (s : Bool) (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "K" => field ℚ N hn
local notation "E" => field Constants N hn
local notation "F" => field k N hn
local notation "P" => closedPoints (model Constants N hn)
local instance : Algebra k F := (field k N hn).toSubalgebra.algebra
local notation "Base" => ring s ℚ N hn
local notation "Chart" => ring s Constants N hn
attribute [local instance] CompactChart.fieldAlgebra CompactChart.baseToField pointAction
local instance : IsGalois K E := isGalois_constants N hn
local instance : Algebra.IsAlgebraic K E := (isGalois_constants N hn).to_normal.toIsAlgebraic

private theorem chart_transitive (v w : HeightOneSpectrum Chart)
    (h : v.asIdeal.under Base = w.asIdeal.under Base) : ∃ σ : Gal(E/K), chartPerm s N hn σ v = w := by
  exact @abstract_transitive Base Chart K E _ (dedekind s ℚ N hn) _ (dedekind s Constants N hn)
    _ _ _ (fraction s ℚ N hn) _ (fraction s Constants N hn) (baseAlgebra s Constants N hn)
    (fieldAlgebra Constants N hn) (baseToField s Constants N hn) (scalarChartTower s Constants N hn)
    (baseFractionTower s Constants N hn) (isGalois_constants N hn).to_normal.toIsAlgebraic
    (integral s Constants N hn) (isGalois_constants N hn) v w h

private theorem chart_fiber_orbit (v w : HeightOneSpectrum Chart)
    (h : closedProjection Constants N hn (point s Constants N hn v) =
      closedProjection Constants N hn (point s Constants N hn w)) :
    ∃ σ : Gal(E/K), σ • point s Constants N hn v = point s Constants N hn w := by
  let : Module Base Chart := (baseAlgebra s Constants N hn).toModule
  let : Module.IsTorsionFree Base Chart := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (TensorChartPlaces.inclusion_injective Constants Base Chart (scalar s Constants N hn))
  have hv : v.asIdeal.LiesOver (v.under Base).asIdeal := ⟨rfl⟩
  have hw : w.asIdeal.LiesOver (w.under Base).asIdeal := ⟨rfl⟩
  rw [closedProjection_point s Constants N hn _ v hv,closedProjection_point s Constants N hn _ w hw] at h
  obtain ⟨σ,hσ⟩ := chart_transitive s N hn v w (congrArg HeightOneSpectrum.asIdeal (point_injective s ℚ N hn h))
  exact ⟨σ,(conjugate_chart N hn s σ v).trans (congrArg _ hσ)⟩

private theorem finite_same (y z : P) (h : closedProjection Constants N hn y = closedProjection Constants N hn z) :
    y.val ∈ Set.range (affineOpen Constants N hn) ↔ z.val ∈ Set.range (affineOpen Constants N hn) := by
  rw [finite_iff_order,finite_iff_order]
  let j := parameterUnit ℚ N hn
  have unit : Units.map (rationalInclusion Constants N hn).toMonoidHom j = parameterUnit Constants N hn :=
    Units.ext (parameter_change Constants N hn)
  have e := (extends_iff_pullback_eq N hn _ _).mp (extends_principal N hn j)
  rw [unit] at e
  rw [← e,pullback_apply,pullback_apply,h]

theorem fiber_transitive (y z : P) (h : closedProjection Constants N hn y = closedProjection Constants N hn z) :
    ∃ σ : Gal(E/K), σ • y = z := by
  have hh := finite_same N hn y z h
  by_cases hy : y.val ∈ Set.range (affineOpen Constants N hn)
  · obtain ⟨v,hv⟩ := (in_finite_chart_iff Constants N hn y).mpr hy
    obtain ⟨w,hw⟩ := (in_finite_chart_iff Constants N hn z).mpr (hh.mp hy)
    subst y z
    exact chart_fiber_orbit false N hn v w h
  · obtain ⟨v,hv⟩ := exists_inversePoint Constants N hn y hy
    obtain ⟨w,hw⟩ := exists_inversePoint Constants N hn z (fun hz ↦ hy (hh.mpr hz))
    subst y z
    exact chart_fiber_orbit true N hn v w h

end OggCES.J0.CompactGalois
