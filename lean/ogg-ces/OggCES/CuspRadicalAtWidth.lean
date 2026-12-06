import OggCES.FiniteRootBounds
import OggCES.FiniteAnalyticPoles
import OggCES.CDTCommonCusp

/-! # Comparing a meromorphic radical to its width-one radicand at infinity -/

noncomputable section

namespace OggCES.J0.PadicDisc

open Filter Function UpperHalfPlane TraceCongruence
open scoped Topology

/-- The chosen meromorphic radical in its own cusp coordinate satisfies the analytic
power equation obtained by substituting q^w in the width-one radicand. The radicand
may use any representative with the same punctured germs in the upper half-plane. -/
theorem CuspRoot.power_at_width_one {n : ℕ} {F : ℂ → ℂ} (R : CuspRoot n F)
    {f : ℍ → ℂ} {Y : ℂ → ℂ} (mer : MeromorphicAt Y 0)
    (values : ∀ z : ℍ, f z = Y (Periodic.qParam 1 z))
    (agree : ∀ z : ℍ, F =ᶠ[𝓝[≠] (z : ℂ)] f ∘ ofComplex) :
    R.germ ^ n =ᶠ[𝓝[≠] (0 : ℂ)] fun q ↦ Y (q ^ R.width) := by
  have wr : (0 : ℝ) < R.width := by exact_mod_cast R.width_pos
  have reg := AnalyticPoles.eventually_analytic (w := 1) one_pos
    (f := f) ⟨Y, mer, by simpa only [Nat.cast_one] using values⟩
  have near := (tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto wr)).eventually reg
  have eqn := cusp_pow_of_regular R.width_pos R.normal
    (fun z ↦ (R.power z).trans (agree z)) R.at_infinity near
  have small : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖q‖ < 1 :=
    mem_nhdsWithin_of_mem_nhds (by simpa [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℂ) one_pos)
  filter_upwards [eqn, self_mem_nhdsWithin, small] with q h nq sq
  let v := Periodic.invQParam R.width q
  let z : ℍ := ⟨v, Periodic.im_invQParam_pos_of_norm_lt_one wr sq nq⟩
  have param : Periodic.qParam R.width z = q := Periodic.qParam_right_inv wr.ne' nq
  have atOne : Periodic.qParam 1 z = q ^ R.width := by
    rw [← param]
    simpa only [one_mul, Nat.cast_one] using (OggCES.CDT.qParam_power_at_width one_pos R.width_pos z).symm
  rw [cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ nq] at h
  have eqz : ofComplex v = z := ofComplex_apply z
  change R.germ q ^ n = f (ofComplex ((ofComplex v : ℍ) : ℂ)) at h
  rw [ofComplex_apply, eqz] at h
  exact h.trans ((values z).trans (congrArg Y atOne))

/-- The n-th power of each of the ordinary and translated analytic branches in the
parameter of its own cusp. -/
theorem CuspRoot.power_at_normalized_unit {n : ℕ} {F : ℂ → ℂ} (R : CuspRoot n F)
    {f : ℍ → ℂ} {Y U : ℂ → ℂ} (mer : MeromorphicAt Y 0)
    (values : ∀ z : ℍ, f z = Y (Periodic.qParam 1 z))
    (agree : ∀ z : ℍ, F =ᶠ[𝓝[≠] (z : ℂ)] f ∘ ofComplex)
    (b : ℤ) (c : ℂ) (unit : Y =ᶠ[𝓝[≠] (0:ℂ)] fun q ↦ q^b * c * U q) :
    R.germ ^ n =ᶠ[𝓝[≠] (0 : ℂ)] fun q ↦ q^((R.width : ℤ)*b) * c * U (q^R.width) := by
  have tp : Tendsto (fun q : ℂ ↦ q^R.width) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [← zero_pow R.width_pos.ne' (M₀ := ℂ)]
      exact (continuousAt_id.pow R.width : ContinuousAt (fun q : ℂ ↦ q^R.width) 0).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q nq
      exact pow_ne_zero _ nq
  filter_upwards [R.power_at_width_one mer values agree, tp.eventually unit] with q h h'
  rw [h,h',zpow_mul]
  simp only [zpow_natCast]

end OggCES.J0.PadicDisc

