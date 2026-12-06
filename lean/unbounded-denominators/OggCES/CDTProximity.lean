module
public import OggCES.CDTBoundaryMultiplier
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.Liouville

/-! Circle means of holomorphic functions and estimates for units on a disk. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open Set Function Filter Metric Real Complex InnerProductSpace
open scoped Topology

def logSize (x : ℂ) := Real.log (max 1 ‖x‖)
def proximity (r : ℝ) (f : ℂ → ℂ) := circleAverage (fun z ↦ logSize (f z)) 0 r

theorem logSize_nonneg (x : ℂ) : 0 ≤ logSize x := Real.log_nonneg (le_max_left ..)

theorem continuous_logSize : Continuous logSize :=
  (continuous_const.sup continuous_norm).log (fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne')

theorem logSize_mul (x y : ℂ) : logSize (x*y) ≤ logSize x + logSize y := by
  have hx : 1 ≤ max 1 ‖x‖ := le_max_left ..
  have hy : 1 ≤ max 1 ‖y‖ := le_max_left ..
  rw [logSize,logSize,logSize,← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left ..))
  rw [norm_mul,max_le_iff]
  exact ⟨one_le_mul_of_one_le_of_one_le hx hy,mul_le_mul (le_max_right ..) (le_max_right ..) (norm_nonneg _) (by positivity)⟩

theorem logSize_one_sub (x : ℂ) : logSize (1-x) ≤ Real.log 2 + logSize x := by
  rw [logSize,logSize,← Real.log_mul (by norm_num) (by positivity)]
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left ..))
  have h := norm_sub_le (1:ℂ) x
  rw [norm_one] at h
  exact max_le (by linarith [le_max_left 1 ‖x‖]) (by linarith [le_max_left 1 ‖x‖, le_max_right 1 ‖x‖])

theorem logSize_pow (x : ℂ) (n : ℕ) : logSize (x^n) = n*logSize x := by
  unfold logSize
  rw [norm_pow]
  by_cases h : ‖x‖ ≤ 1
  · simp [max_eq_left h,max_eq_left (pow_le_one₀ (norm_nonneg _) h)]
  · rw [max_eq_right (le_of_not_ge h),max_eq_right (one_le_pow₀ (le_of_not_ge h)),Real.log_pow]

theorem proximity_nonneg (r : ℝ) (f : ℂ → ℂ) : 0 ≤ proximity r f :=
  circleAverage_nonneg_of_nonneg (fun z _ ↦ logSize_nonneg (f z))

theorem proximity_integrable {r : ℝ} {f : ℂ → ℂ} (h : ContinuousOn f (sphere 0 |r|)) :
    CircleIntegrable (fun z ↦ logSize (f z)) 0 r :=
  (continuous_logSize.comp_continuousOn h).circleIntegrable'

theorem proximity_mul_le {r : ℝ} {f g : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 |r|))
    (hg : ContinuousOn g (sphere 0 |r|)) : proximity r (f*g) ≤ proximity r f + proximity r g := by
  unfold proximity
  rw [← circleAverage_fun_add (proximity_integrable hf) (proximity_integrable hg)]
  exact circleAverage_mono (proximity_integrable (hf.mul hg))
    ((proximity_integrable hf).add (proximity_integrable hg)) (fun z _ ↦ logSize_mul _ _)

theorem proximity_one_sub {r : ℝ} {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 |r|)) :
    proximity r (1-f) ≤ Real.log 2 + proximity r f := by
  let C := fun _ : ℂ ↦ Real.log 2
  have ci : CircleIntegrable C 0 r := continuousOn_const.circleIntegrable'
  have h := circleAverage_mono (proximity_integrable (continuousOn_const.sub hf)) (ci.add (proximity_integrable hf))
    (fun z _ ↦ logSize_one_sub (f z))
  simpa only [proximity, C, Pi.sub_apply, Pi.one_apply, circleAverage_add ci (proximity_integrable hf), circleAverage_const] using h

theorem proximity_pow (r : ℝ) (f : ℂ → ℂ) (n : ℕ) : proximity r (f^n) = n * proximity r f := by
  unfold proximity
  simp only [Pi.pow_apply,logSize_pow,← smul_eq_mul,circleAverage_fun_smul]

/-- The first main theorem for a holomorphic unit on a disk. -/
theorem proximity_inv_unit {r : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 |r|))
    (nz : ∀ z ∈ closedBall 0 |r|, f z ≠ 0) :
    proximity r f⁻¹ = proximity r f - Real.log ‖f 0‖ := by
  have har : HarmonicOnNhd (fun z ↦ Real.log ‖f z‖) (closedBall 0 |r|) :=
    fun z hz ↦ (hf z hz).harmonicAt_log_norm (nz z hz)
  have c := hf.continuousOn.mono sphere_subset_closedBall
  have eq (x : ℂ) (ne : x ≠ 0) : logSize x⁻¹ = logSize x - Real.log ‖x‖ := by
    unfold logSize
    rw [norm_inv]
    have pos := norm_pos_iff.mpr ne
    by_cases le : ‖x‖ ≤ 1
    · rw [max_eq_left le,max_eq_right ((one_le_inv₀ pos).2 le),Real.log_inv,Real.log_one,zero_sub]
    · rw [max_eq_right (le_of_not_ge le),max_eq_left (inv_le_one_of_one_le₀ (le_of_not_ge le)),Real.log_one,sub_self]
  calc proximity r f⁻¹ = circleAverage ((fun z ↦ logSize (f z)) - fun z ↦ Real.log ‖f z‖) 0 r :=
         circleAverage_congr_sphere (fun z hz ↦ eq _ (nz z (sphere_subset_closedBall hz)))
       _ = _ := by rw [circleAverage_sub (proximity_integrable c) (har.continuousOn.mono sphere_subset_closedBall).circleIntegrable',har.circleAverage_eq]; rfl

end OggCES.CDT

