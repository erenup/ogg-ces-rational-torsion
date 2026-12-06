module

public import OggCES.CDTHolonomyBound
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.Algebraic.Basic

/-! A finite rank bound and an algebraicity criterion for series with
integer coefficients admitting a common expanding disc parametrization. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT

open Metric J0 Polynomial

/-- The bound only depends on the two radii, the expansion factor, and the
outer bound for the parameter. The boundary norms of the other functions
can vary with the family. -/
theorem integral_rank_bounded {K : Type*} [Field K] [Algebra (RatFunc ℚ) K]
    (embed : PowerSeries ℤ →+* K) (p : PowerSeries ℤ)
    (parameter : embed p = algebraMap (RatFunc ℚ) K RatFunc.X) {u : PowerSeries ℂ}
    {r L : ℝ} (a : TwoDiscs p u r 1 L) (hr : 0 < r) (r1 : r ≤ 1)
    (hL : 1 ≤ L) (expand : 1 < ‖u.constantCoeff‖) :
    ∃ M : ℕ, ∀ D : ℕ, ∀ f : Fin D → PowerSeries ℤ,
      LinearIndependent (RatFunc ℚ) (fun i ↦ embed (f i)) →
      ∀ B T : ℝ, 1 ≤ B → 0 < T → (∀ i, TwoDiscs (f i) u r B T) → D ≤ M := by
  have lb := Real.log_pos expand
  obtain ⟨q, hq⟩ := exists_nat_gt (max 0 (-Real.log r / Real.log ‖u.constantCoeff‖))
  have qpos : 0 < (q:ℝ) := (le_max_left _ _).trans_lt hq
  have qn : 0 < q := by exact_mod_cast qpos
  have pos : 0 < Real.log ‖u.constantCoeff‖ + Real.log r / q := by
    have h := (div_lt_iff₀ lb).mp ((le_max_right _ _).trans_lt hq)
    rw [← neg_lt_iff_pos_add']
    apply (lt_div_iff₀ qpos).mpr
    nlinarith
  obtain ⟨M, bound⟩ := exists_nat_gt (((q+1:ℝ) * Real.log L) /
    (Real.log ‖u.constantCoeff‖ + Real.log r / q))
  refine ⟨M, fun D f indep B T hB hT v ↦ ?_⟩
  have h := holonomy_rank_bound embed p parameter f indep a v hr r1 hB hT hL expand.le q qn
  rw [Fintype.card_fin] at h
  exact_mod_cast ((le_div_iff₀ pos).mpr h).trans bound.le

private theorem analyticAt_center {g : ℂ → ℂ} {r : ℝ} (pos : 0 < r)
    (h : DiffContOnCl ℂ g (ball 0 r)) : AnalyticAt ℂ g 0 :=
  h.differentiableOn.analyticAt (ball_mem_nhds _ pos)

private def powerDiscs {f : PowerSeries ℤ} {u : PowerSeries ℂ} {r B T : ℝ}
    (v : TwoDiscs f u r B T) (hr : 0 < r) (hB : 1 ≤ B) (hT : 1 ≤ T) {D : ℕ} (i : Fin D) :
    TwoDiscs (f^i.val) u r (B^D) (T^D) where
  inner := v.inner ^ i.val
  outer := v.outer ^ i.val
  inner_regular := ⟨v.inner_regular.differentiableOn.pow _, v.inner_regular.continuousOn.pow _⟩
  outer_regular := ⟨v.outer_regular.differentiableOn.pow _, v.outer_regular.continuousOn.pow _⟩
  inner_series := by rw [map_pow, v.inner_series, RootExpansion.taylorAtZero_pow (analyticAt_center hr v.inner_regular)]
  outer_series := by
    have hs : PowerSeries.HasSubst (PowerSeries.X * u) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    rw [RootExpansion.taylorAtZero_pow (analyticAt_center hr v.inner_regular), PowerSeries.subst_pow hs,
      v.outer_series, RootExpansion.taylorAtZero_pow (analyticAt_center one_pos v.outer_regular)]
  inner_norm z hz := by
    simp only [Pi.pow_apply, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (v.inner_norm _ hz) _).trans (pow_le_pow_right₀ hB i.isLt.le)
  outer_norm z hz := by
    simp only [Pi.pow_apply, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (v.outer_norm _ hz) _).trans (pow_le_pow_right₀ hT i.isLt.le)

/-- Algebraicity over ℚ(p) follows from the integral two-disc hypotheses.
No prior algebraic equation for f, or modularity of f, is assumed. -/
theorem algebraic_of_expanding_parameter {K : Type*} [Field K] [Algebra (RatFunc ℚ) K]
    (embed : PowerSeries ℤ →+* K) (p f : PowerSeries ℤ)
    (parameter : embed p = algebraMap (RatFunc ℚ) K RatFunc.X) {u : PowerSeries ℂ}
    {r L B T : ℝ} (a : TwoDiscs p u r 1 L) (v : TwoDiscs f u r B T)
    (hr : 0 < r) (r1 : r ≤ 1) (hL : 1 ≤ L) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (expand : 1 < ‖u.constantCoeff‖) : IsAlgebraic (RatFunc ℚ) (embed f) := by
  obtain ⟨M, hM⟩ := integral_rank_bounded embed p parameter a hr r1 hL expand
  by_contra tr
  let ev := aeval (R := RatFunc ℚ) (embed f)
  have inj : Function.Injective ev := transcendental_iff_injective.mp tr
  have li := (basisMonomials (RatFunc ℚ)).linearIndependent.map' ev.toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)
  have powLI : LinearIndependent (RatFunc ℚ) (fun i : Fin (M+1) ↦ embed (f^i.val)) := by
    simpa [Function.comp_def, ev, coe_basisMonomials, ← X_pow_eq_monomial] using
      li.comp (fun i : Fin (M+1) ↦ i.val) Fin.val_injective
  have bad := hM (M+1) _ powLI (B^(M+1)) (T^(M+1)) (one_le_pow₀ hB)
    (pow_pos (zero_lt_one.trans_le hT) _) (fun i ↦ powerDiscs v hr hB hT i)
  omega

end OggCES.CDT

