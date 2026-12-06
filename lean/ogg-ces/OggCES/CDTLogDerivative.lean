import OggCES.CDTProximity
import Mathlib.Analysis.Convex.Contractible

/-! The logarithmic derivative estimate for functional units in the disk.
Only powers of the inverse gap between radii enter the pointwise estimate. -/

section
noncomputable section
namespace OggCES.CDT
open Set Function Filter Metric Real Complex InnerProductSpace
open scoped Topology

private theorem kernel_le {R s : ℝ} {w z : ℂ} (small : ‖w‖ ≤ s) (gap : s < R)
    (hz : ‖z‖ = R) : 0 ≤ poissonKernel 0 w z ∧ poissonKernel 0 w z ≤ 2*R/(R-s) := by
  have hr := (norm_nonneg w).trans small
  have pos := lt_of_le_of_lt hr gap
  have near : R-‖w‖ ≤ ‖z-w‖ := by simpa [hz] using norm_sub_norm_le z w
  have dg : 0 < R-‖w‖ := by linarith
  have nd : 0 < ‖z-w‖ := dg.trans_le near
  simp only [poissonKernel_def,sub_zero,hz]
  constructor
  · exact div_nonneg (by nlinarith [mul_nonneg dg.le (show 0 ≤ R+‖w‖ by positivity)]) (sq_nonneg _)
  · apply (div_le_div_iff₀ (sq_pos_of_pos nd) (by linarith : 0 < R-s)).mpr
    calc (R^2-‖w‖^2)*(R-s) ≤ (R+‖w‖)*(R-‖w‖)^2 := by
           rw [sq_sub_sq]
           nlinarith [mul_nonneg (mul_nonneg dg.le (show 0 ≤ R+‖w‖ by positivity)) (sub_nonneg.mpr small)]
         _ ≤ (2*R)*‖z-w‖^2 := mul_le_mul (by linarith) (by gcongr) (sq_nonneg _) (by positivity)

/-- The circle mean of the positive log bounds the real logarithm inside
the circle by the Poisson integral formula. -/
theorem log_norm_le_proximity {g : ℂ → ℂ} {R s : ℝ} {w : ℂ} (small : ‖w‖ ≤ s) (gap : s < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (nz : ∀ z ∈ closedBall 0 R, g z ≠ 0) :
    Real.log ‖g w‖ ≤ (2*R/(R-s)) * proximity R g := by
  have rp : 0 < R := (norm_nonneg _).trans_lt (small.trans_lt gap)
  have inside : w ∈ ball 0 R := mem_ball_zero_iff.mpr (small.trans_lt gap)
  have har : HarmonicOnNhd (fun z ↦ Real.log ‖g z‖) (closedBall 0 R) :=
    fun z hz ↦ (hg z hz).harmonicAt_log_norm (nz z hz)
  have kn : ContinuousOn (poissonKernel 0 w) (sphere (0 : ℂ) |R|) := by
    intro z hz
    have zw : z ≠ w := by
      intro e
      rw [e, abs_of_pos rp, mem_sphere_zero_iff_norm] at hz
      linarith
    have den : ‖z - w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr zw))
    change ContinuousWithinAt (fun t : ℂ ↦ (‖t - 0‖ ^ 2 - ‖w - 0‖ ^ 2) /
      ‖(t - 0) - (w - 0)‖ ^ 2) _ z
    simp only [sub_zero]
    fun_prop (disch := assumption)
  have inc : sphere (0:ℂ) |R| ⊆ closedBall 0 R := by rw [abs_of_pos rp]; exact sphere_subset_closedBall
  rw [← har.circleAverage_poissonKernel_smul inside]
  change circleAverage _ 0 R ≤ (2*R/(R-s)) • circleAverage (fun z ↦ logSize (g z)) 0 R
  rw [← circleAverage_smul]
  apply circleAverage_mono ((kn.smul (har.continuousOn.mono inc)).circleIntegrable')
    ((continuousOn_const.smul (continuous_logSize.comp_continuousOn (hg.continuousOn.mono inc))).circleIntegrable')
  intro z hz
  have h := kernel_le small gap (by simpa [mem_sphere_iff_norm,abs_of_pos rp] using hz)
  change poissonKernel 0 w z * Real.log ‖g z‖ ≤ (2*R/(R-s)) * logSize (g z)
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (norm_pos_iff.mpr (nz z (inc hz))) (le_max_right ..)) h.1).trans
    (mul_le_mul_of_nonneg_right h.2 (logSize_nonneg _))

private theorem analytic_log_on_ball {g : ℂ → ℂ} {R : ℝ} (rp : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (nz : ∀ z ∈ ball 0 R, g z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball 0 R) ∧ ∀ z ∈ ball 0 R,
      Complex.exp (L z) = g z ∧ deriv L z = deriv g z/g z := by
  let _ := (convex_ball (0:ℂ) R).contractibleSpace ⟨0,mem_ball_self rp⟩
  have sc : IsSimplyConnected (ball (0:ℂ) R) := inferInstanceAs (SimplyConnectedSpace (ball (0:ℂ) R))
  obtain ⟨L,cont,eq⟩ := exists_continuousOn_eqOn_exp_comp sc isOpen_ball hg.continuousOn
    (fun ⟨z,hz,e⟩ ↦ nz z hz e)
  have der (z : ℂ) (hz : z ∈ ball 0 R) : HasDerivAt L (deriv g z / g z) z := by
    have de := HasDerivAt.of_comp_left ((cont z hz).continuousAt (isOpen_ball.mem_nhds hz))
      (hasDerivAt_exp (L z)) (hg z hz).differentiableAt.hasDerivAt (exp_ne_zero _) (eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))
    simpa [show exp (L z) = g z from eq hz] using de
  exact ⟨L,DifferentiableOn.analyticOnNhd (fun z hz ↦ (der z hz).differentiableAt.differentiableWithinAt)
    isOpen_ball, fun z hz ↦ ⟨eq hz,(der z hz).deriv⟩⟩

/-- Pointwise logarithmic derivative bound for a normalized holomorphic unit. -/
theorem logDerivative_norm_le {g : ℂ → ℂ} {r R : ℝ} {z : ℂ} (hr : 0 ≤ r) (gap : r < R) (cap : R ≤ 1)
    (hz : ‖z‖ ≤ r) (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (nz : ∀ w ∈ closedBall 0 R, g w ≠ 0)
    (g0 : g 0 = 1) :
    ‖deriv g z / g z‖ ≤ 10*Real.exp 2*(1+proximity R g)/(R-r)^2 := by
  let d := (R-r)/2
  let s := r+d
  have dp : 0 < d := by dsimp [d]; linarith
  have gs : s < R := by dsimp [s,d]; linarith
  have rp := hr.trans_lt gap
  let B := 1+(2*R/(R-s))*proximity R g
  have m := proximity_nonneg R g
  have bp : 0 < B := by dsimp [B]; positivity
  have bound (w : ℂ) (hw : ‖w‖ ≤ s) : |Real.log ‖g w‖| ≤ B := by
    have h := log_norm_le_proximity hw gs hg nz
    have hi := log_norm_le_proximity hw gs (fun x hx ↦ (hg x hx).inv (nz x hx) : AnalyticOnNhd ℂ g⁻¹ _)
      (fun x hx ↦ inv_ne_zero (nz x hx))
    have invmean := proximity_inv_unit (r := R) (by simpa [abs_of_pos rp] using hg) (by simpa [abs_of_pos rp] using nz)
    rw [invmean,g0,norm_one,Real.log_one,sub_zero] at hi
    simp only [Pi.inv_apply,norm_inv,Real.log_inv] at hi
    dsimp [B]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨L,hL,eL⟩ := analytic_log_on_ball rp (hg.mono ball_subset_closedBall)
    (fun w hw ↦ nz w (ball_subset_closedBall hw))
  let H := fun w ↦ Complex.exp ((L w - L z)/(B:ℂ))
  have inc : closedBall z d ⊆ ball (0:ℂ) R := by
    intro w hw
    have dist : ‖w-z‖ ≤ d := by simpa [mem_closedBall,dist_eq_norm] using hw
    exact mem_ball_zero_iff.mpr ((show ‖w‖ ≤ s by dsimp [s]; linarith [norm_sub_norm_le w z]).trans_lt gs)
  have hH : AnalyticOnNhd ℂ H (closedBall z d) := fun w hw ↦ (((hL w (inc hw)).sub analyticAt_const).div_const).cexp
  have size (w : ℂ) (hw : w ∈ sphere z d) : ‖H w‖ ≤ Real.exp 2 := by
    have ws : ‖w‖ ≤ s := by
      have dd := mem_sphere_iff_norm.mp hw
      dsimp [s]; linarith [norm_sub_norm_le w z]
    have zs : ‖z‖ ≤ s := by dsimp [s]; linarith
    have re (v : ℂ) (hv : ‖v‖ ≤ s) : (L v).re = Real.log ‖g v‖ := by
      rw [← (eL v (mem_ball_zero_iff.mpr (hv.trans_lt gs))).1,norm_exp,Real.log_exp]
    change ‖cexp _‖ ≤ _
    rw [norm_exp,Real.exp_le_exp,div_ofReal_re,sub_re,re w ws,re z zs]
    exact (div_le_iff₀ bp).mpr (by linarith [(abs_le.mp (bound w ws)).2,(abs_le.mp (bound z zs)).1])
  have est := norm_deriv_le_of_forall_mem_sphere_norm_le dp
    ((hH.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl) size
  have zr : z ∈ ball 0 R := mem_ball_zero_iff.mpr (hz.trans_lt gap)
  have der : deriv H z = (deriv g z / g z)/(B:ℂ) := by
    have dh := (((hL z zr).differentiableAt.hasDerivAt.sub_const (L z)).div_const (B:ℂ)).cexp
    simpa [H,(eL z zr).2] using dh.deriv
  rw [der,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp] at est
  apply ((div_le_iff₀ bp).mp est).trans
  calc Real.exp 2/d*B = Real.exp 2*(2*(R-r)+8*R*proximity R g)/(R-r)^2 := by
         dsimp [B,s,d]
         rw [show R-(r+(R-r)/2) = (R-r)/2 by ring]
         field_simp [sub_ne_zero.mpr gap.ne']
         ring
       _ ≤ _ := by
         apply (div_le_div_iff_of_pos_right (sq_pos_of_pos (sub_pos.mpr gap))).mpr
         rw [show 10*Real.exp 2*(1+proximity R g) = Real.exp 2*(10*(1+proximity R g)) by ring]
         apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
         nlinarith [mul_nonneg (sub_nonneg.mpr cap) m]

end OggCES.CDT
