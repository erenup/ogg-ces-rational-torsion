import OggCES.TowerInteriorValuations
import OggCES.ComplexPoleBounds
import OggCES.RootCongruenceCriterion

/-! # Integral clearing forms for both signs of a tower generator's interior orders -/

noncomputable section

namespace OggCES.J0.CongruenceFourier

open UpperHalfPlane Filter Function WithZero Polynomial
open scoped Topology Polynomial Manifold

theorem TowerGenerator.integer_order (i : TowerGenerator) (nz : i.value ≠ 0) (z : ℍ) :
    AnalyticPoles.order i.f z = ((-log (towerValuation z i.value) : ℤ) : WithTop ℤ) := by
  have finite : AnalyticPoles.order i.f z ≠ ⊤ := by
    intro inf
    exact ((map_ne_zero (towerValuation z)).mpr nz) (by rw [towerValuation_generator,inf]; rfl)
  obtain ⟨e,he⟩ := WithTop.ne_top_iff_exists.mp finite
  rw [towerValuation_generator,← he,DiscCenter.expNegOrder_coe,log_exp,neg_neg]

private theorem clearing_order_finite {P : ℤ[X]} (np : P ≠ 0) (z : ℍ) :
    ∃ d : ℤ, meromorphicOrderAt (PoleClearing.clearingForm P ∘ ofComplex) (z:ℂ) = d ∧ 0 ≤ d := by
  let F := PoleClearing.clearingForm P ∘ ofComplex
  have hol : AnalyticOnNhd ℂ F {x | 0 < x.im} := fun t ht ↦
    (UpperHalfPlane.mdifferentiable_iff.mp (PoleClearing.clearingForm P).holo').analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds ht)
  have fin : meromorphicOrderAt F (z:ℂ) ≠ ⊤ := by
    intro ht
    have van := hol.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
      z.im_pos (meromorphicOrderAt_eq_top_iff.mp ht).frequently
    obtain ⟨t,nt⟩ := RootCongruence.clearingForm_nonzero np
    exact nt (by simpa [F] using van t.im_pos)
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp fin
  have nonneg := (hol (z:ℂ) z.im_pos).meromorphicOrderAt_nonneg
  rw [← hd] at nonneg
  exact ⟨d,hd.symm,by exact_mod_cast nonneg⟩

/-- For a tower function whose zeros and poles have algebraic j-values, a single
integer polynomial gives a bound for both signs of its order. Every nonzero
multiple gives the same bound with its own clearing form. -/
theorem TowerGenerator.clearing_orders (i : TowerGenerator) (nz : i.value ≠ 0)
    (algebraic : ∀ z : ℍ, towerValuation z i.value ≠ 1 → IsAlgebraic ℤ (analyticJ z)) :
    ∃ A : ℤ[X], A ≠ 0 ∧ ∀ P : ℤ[X], P ≠ 0 → A ∣ P → ∀ z : ℍ, ∃ d e : ℤ,
      meromorphicOrderAt (PoleClearing.clearingForm P ∘ ofComplex) (z:ℂ) = d ∧
      AnalyticPoles.order i.f z = e ∧ -d ≤ e ∧ e ≤ d := by
  classical
  let j := towerRepresentative i.value⁻¹
  have jv : j.value = i.value⁻¹ := representative_value _
  have jn : j.value ≠ 0 := jv ▸ inv_ne_zero nz
  obtain ⟨S,L,hL⟩ := AnalyticPoles.congruence_finite_support i.modular
  obtain ⟨T,H,hH⟩ := AnalyticPoles.congruence_finite_support j.modular
  let points := (S ∪ T).filter (IsAlgebraic ℤ)
  obtain ⟨A,an,zeros⟩ := PoleClearing.polynomial_for_poles points (fun _ ↦ L+H)
    (fun _ h ↦ (Finset.mem_filter.mp h).2)
  refine ⟨A,an,fun P pn dv z ↦ ?_⟩
  let e := -log (towerValuation z i.value)
  have ei : AnalyticPoles.order i.f z = (e : WithTop ℤ) := i.integer_order nz z
  have ej : AnalyticPoles.order j.f z = ((-e : ℤ) : WithTop ℤ) := by
    rw [j.integer_order jn z,jv,map_inv₀,log_inv]
  have bounds := (hL z).2
  have bounds' := (hH z).2
  rw [ei] at bounds
  rw [ej] at bounds'
  have lo : -(L:ℤ) ≤ e := by exact_mod_cast bounds
  have hi : -(H:ℤ) ≤ -e := by exact_mod_cast bounds'
  obtain ⟨d,hd,d0⟩ := clearing_order_finite pn z
  refine ⟨d,e,hd,ei,?_⟩
  by_cases zero : e = 0
  · omega
  have alg := algebraic z (fun same ↦ zero (by simp [e,same]))
  have mem : analyticJ z ∈ points := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,alg⟩
    by_contra outside
    have notin := not_or.mp (fun h ↦ outside (Finset.mem_union.mpr h))
    have a := (hL z).1 notin.1
    have b := (hH z).1 notin.2
    rw [ei] at a
    rw [ej] at b
    have aa : 0 ≤ e := by exact_mod_cast a
    have bb : 0 ≤ -e := by exact_mod_cast b
    omega
  have divP := (zeros (analyticJ z) mem).trans (map_dvd (Polynomial.mapRingHom (Int.castRingHom ℂ)) dv)
  have bound := PoleClearing.order_clearingForm P z (L+H) divP
  rw [hd] at bound
  have lb : (L:ℤ) + H ≤ d := by exact_mod_cast bound
  omega

end OggCES.J0.CongruenceFourier

