module
public import OggCES.CDTLambdaHolonomy
public import OggCES.CDTWeakFieldHolonomy

/-! The absolute O(N³ log N) estimate at the true lambda parameter. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open Metric

private theorem gamma_one_le {N : ℕ} (h : 2 ≤ N) : 1 ≤ normalizedGammaFactor N := by
  obtain ⟨rp,small⟩ := shrinkRadius_mem (show 0<N by omega)
  have gain := gamma_factor_after_shrinking h
  change 1 + _ ≤ shrinkRadius N * normalizedGammaFactor N at gain
  have one : 1 ≤ shrinkRadius N * normalizedGammaFactor N := by
    exact (le_add_of_nonneg_right (by positivity)).trans gain
  by_contra! lt
  linarith [mul_lt_mul_of_pos_left lt rp]

theorem LambdaHolonomyChart.derivative_bound {N : ℕ} {hn : 0<N} {F : ℂ → ℂ}
    (chart : CDT.LambdaHolonomyChart N hn F) (gain : Schwarz.scale N ≤ ‖deriv F 0‖) :
    shrinkRadius N * normalizedGammaFactor N ≤ ‖chart.substitution.constantCoeff‖ := by
  have rp := (shrinkRadius_mem hn).1
  have pos : 0 < rootSixteen N := zero_lt_one.trans_le (rootSixteen_one_le N)
  rw [chart.slope,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,le_div_iff₀ pos]
  change rootSixteen N * normalizedGammaFactor N ≤ ‖deriv F 0‖ at gain
  linarith only [mul_le_mul_of_nonneg_right gain rp.le]

/-- Any full disk map at the Schwarz derivative threshold gives the desired
upper degree estimate as soon as its pullbacks of weak functions extend.
The parameter chart and logarithmic boundary estimate are constructed. -/
theorem absolute_degree_of_disk_continuation :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) (level : 2 ≤ N) (F : ℂ → ℂ),
      AnalyticOnNhd ℂ F (ball 0 1) → F 0=0 → (∀ z ∈ ball 0 1, deriv F z ≠ 0) →
      Schwarz.scale N ≤ ‖deriv F 0‖ → (∀ z ∈ ball 0 1, F z^N ≠ 1) →
      ∀ a : CDT.LambdaHolonomyChart N (by omega) F,
        ContinuationAt (by omega : 0<N) a.substitution a.radius →
        FiniteDimensional base (R N) ∧
          (Module.finrank base (R N):ℝ) ≤ C*(N:ℝ)^3*(1+Real.log (4*(N:ℝ)^3)) := by
  obtain ⟨C,cp,H⟩ := scaledChart_mean_growth
  refine ⟨108*C,by positivity,?_⟩
  intro N level F hol f0 et gain av a extension
  have slope : 1 ≤ ‖deriv F 0‖ :=
    (one_le_mul_of_one_le_of_one_le (rootSixteen_one_le N) (gamma_one_le level)).trans gain
  have upper := H N level F hol f0 et slope av
  obtain ⟨finite,bound⟩ := weak_field_degree _ a.discs a.radius_pos a.radius_lt.le a.cap_ge
    level (LambdaHolonomyChart.derivative_bound a gain) extension
  rw [a.outer_eq] at bound
  refine ⟨finite,bound.trans ?_⟩
  calc
    _ ≤ 108*(N:ℝ)^3 * (C*(1+Real.log (4*(N:ℝ)^3))) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = _ := by ring

end OggCES.CDT.WeakFields
