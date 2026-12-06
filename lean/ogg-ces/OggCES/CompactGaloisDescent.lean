import OggCES.CompactGaloisAction
import OggCES.RationalDivisorDescent

/-! Open stabilizers of geometric Weil divisors and descent of invariant
divisor classes on the proper normalized curve. -/

section
noncomputable section
namespace OggCES.J0.CompactGalois
open AlgebraicGeometry NormalizedCharts GlobalTate CompactWeil CompactChart FourierGalois
open IsDedekindDomain Filter OggCES.DivisorDescent
open CuspCoordinate
open scoped Topology
private theorem fixed_element_eventually (K L : Type) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (b : L) : ∀ᶠ σ : Gal(L/K) in 𝓝 1, σ b = b := by
  let : Algebra.IsIntegral K L := (inferInstance : IsGalois K L).to_normal.toIsAlgebraic.isIntegral
  exact (stabilizer_isOpen_of_isIntegral (K:=K) b).mem_nhds (MulAction.stabilizer Gal(L/K) b).one_mem

private theorem perm_fixed_of_generators {R : Type} [CommRing R] [IsDedekindDomain R]
    (e : R ≃+* R) (w : HeightOneSpectrum R) (t : Finset R) (ht : Ideal.span (t : Set R) = w.asIdeal)
    (fix : ∀ b ∈ t, e b = b) : HeightOneSpectrum.equivOfRingEquiv e w = w := by
  apply HeightOneSpectrum.ext
  change Ideal.comap e.symm w.asIdeal = w.asIdeal
  rw [Ideal.comap_symm,← ht,Ideal.map_span]
  apply congrArg Ideal.span
  exact (Set.image_congr (g:=id) fix).trans (Set.image_id _)

set_option backward.isDefEq.respectTransparency false
variable (N : ℕ) (hn : N≠0)
local notation "K" => field ℚ N hn
local notation "E" => field Constants N hn
local notation "Y" => model Constants N hn
local notation "P" => closedPoints Y
attribute [local instance] CompactChart.fieldAlgebra pointAction divisorAction
local instance : Algebra Constants E := (field Constants N hn).toSubalgebra.algebra
local instance : IsGalois K E := isGalois_constants N hn


theorem point_fixed_eventually (y : P) : ∀ᶠ σ : Gal(E/K) in 𝓝 1, σ • y = y := by
  classical
  obtain ⟨s,w,rfl⟩ := cover Constants N hn y
  obtain ⟨t,ht⟩ := w.asIdeal.fg_of_isNoetherianRing
  have fixed (b : ring s Constants N hn) : ∀ᶠ σ : Gal(E/K) in 𝓝 1, chartEquiv s N hn σ b = b := by
    filter_upwards [fixed_element_eventually K E b.val] with σ hσ
    exact Subtype.ext ((chartEquiv_value s N hn σ b).trans hσ)
  filter_upwards [(eventually_all_finset t).mpr fun b _ ↦ fixed b] with σ hσ
  change conjugate N hn σ _ = _
  rw [conjugate_chart]
  apply congrArg (point s Constants N hn)
  exact perm_fixed_of_generators _ w t ht hσ

theorem divisor_fixed_eventually (d : Weil Y) : ∀ᶠ σ : Gal(E/K) in 𝓝 1, σ • d = d := by
  filter_upwards [(eventually_all_finset d.support).mpr fun y _ ↦ point_fixed_eventually N hn y] with σ hσ
  change Finsupp.equivMapDomain (MulAction.toPerm σ) d = d
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  exact (Finsupp.mapDomain_congr (g := id) hσ).trans Finsupp.mapDomain_id

def cuspCoordinate : CuspCoordinate K E Constants (Weil Y) where
  principal := fourierPrincipal Constants N hn
  q := InfinitySection.embedding Constants N hn
  equivariant := principal_equivariant N hn
  kernel := fourierPrincipal_kernel Constants N hn
  coefficients σ := by
    obtain ⟨τ,hc,hq⟩ := coefficients_of_automorphism N hn σ
    exact ⟨τ.toRingEquiv,hc,hq⟩

/-- Every fixed class has a fixed Weil representative, and an invariant
principal divisor descends from a rational function on the base. -/
def fixedClassEquiv :
    (fixedDivisors K E (Weil Y) ⧸ (cuspCoordinate N hn).basePrincipal.range) ≃+
      (cuspCoordinate N hn).fixedClasses :=
  (cuspCoordinate N hn).fixedDivisorClassEquiv_of_open_stabilizers (divisor_fixed_eventually N hn)

end OggCES.J0.CompactGalois
