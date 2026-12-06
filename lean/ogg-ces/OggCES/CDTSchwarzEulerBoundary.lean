import OggCES.CDTSchwarzOppositeEdge
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Euler integral of the Schwarz functions on the slit plane and their
complementary-parameter kernel at the third edge. -/

section
noncomputable section
namespace OggCES.CDT.Schwarz
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology

/-- Euler's hypergeometric integral with the standard beta probability. -/
def eulerIntegral (a b p : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (1-(t:ℂ)*z)^(p:ℂ) ∂betaMeasure a b

private theorem kernel_slit {z : ℂ} (hz : z∈slitDomain) {t : ℝ} (ht : t∈Icc 0 1) :
    1-(t:ℂ)*z ∈ Complex.slitPlane := by
  change (t:ℂ)*z∈slitDomain
  simpa only [Complex.real_smul] using (star_slit.smul_mem hz ht.1 ht.2 : t • z ∈ slitDomain)

/-- The integral is holomorphic on the entire common branch cut. -/
theorem eulerIntegral_analytic {a b : ℝ} (ha : 0<a) (hb : 0<b) (p : ℝ) :
    AnalyticOnNhd ℂ (eulerIntegral a b p) slitDomain := by
  let μ := betaMeasure a b
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta ha hb
  apply DifferentiableOn.analyticOnNhd _ open_slitDomain
  intro z hz
  obtain ⟨ε,pe,inc⟩ := Metric.mem_nhds_iff.mp (open_slitDomain.mem_nhds hz)
  let S := closedBall z (ε/2)
  have sub : S ⊆ slitDomain := (closedBall_subset_ball (by linarith : ε/2<ε)).trans inc
  have zin : z∈S := mem_closedBall_self (by positivity)
  let K (x : ℂ) (t : ℝ) := (1-(t:ℂ)*x)^(p:ℂ)
  let D (x : ℂ) (t : ℝ) := (p:ℂ)*(1-(t:ℂ)*x)^((p:ℂ)-1)*(-(t:ℂ))
  have dc : ContinuousOn (fun s : ℂ×ℝ ↦ D s.1 s.2) (S ×ˢ Icc 0 1) := by
    dsimp [D]
    apply ContinuousOn.mul _ (Complex.continuous_ofReal.comp continuous_snd).neg.continuousOn
    apply continuousOn_const.mul
    exact (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)).continuousOn.cpow_const (fun s hs ↦ kernel_slit (sub hs.1) hs.2)
  have kc : ContinuousOn (K z) (Icc 0 1) := (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn.cpow_const (fun _ ht ↦ kernel_slit hz ht)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z (ε/2)).prod (isCompact_Icc (α:=ℝ) (a:=0) (b:=1))).bddAbove_image dc.norm
  obtain ⟨C',hC'⟩ := isCompact_Icc.bddAbove_image kc.norm
  have meas (x : ℂ) : AEStronglyMeasurable (K x) μ := by
    apply Measurable.aestronglyMeasurable
    simp only [K,Complex.cpow_def]
    apply Measurable.ite _ measurable_const (by fun_prop)
    exact (isClosed_eq (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) continuous_const).measurableSet
  have int : Integrable (K z) μ := Integrable.of_bound (meas z) C'
    ((beta_ae a b).mono (fun t ht ↦ hC' ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩))
  apply DifferentiableAt.differentiableWithinAt
  apply HasDerivAt.differentiableAt
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=K) (F':=D)
    (bound:=fun _ ↦ C) (s:=S) (closedBall_mem_nhds z (by positivity)) _
    int _ _ (integrable_const C) _).2
  · exact .of_forall meas
  · dsimp [D]; fun_prop
  · filter_upwards [beta_ae a b] with t ht
    intro x hx
    exact hC ⟨(x,t),⟨hx,⟨ht.1.le,ht.2.le⟩⟩,rfl⟩
  · filter_upwards [beta_ae a b] with t ht
    intro x hx
    simpa only [K,D,Pi.sub_apply,id_eq,zero_sub,mul_one] using
      (((hasDerivAt_const x (1:ℂ)).sub ((hasDerivAt_id x).const_mul (t:ℂ))).cpow_const (c:=(p:ℂ))
        (kernel_slit (sub hx) ⟨ht.1.le,ht.2.le⟩))

/-- Equality of the Euler and Stieltjes representations of the actual
zero-balanced hypergeometric function on the slit plane. -/
theorem eulerIntegral_eq_cutGauss {a : ℝ} (ha : 0<a) (hb : a<1) :
    Set.EqOn (eulerIntegral a a (-a)) (cutGauss a) slitDomain := by
  have z0 : (0:ℂ) ∈ slitDomain := disk_in_slit (mem_ball_self one_pos)
  apply (eulerIntegral_analytic ha ha (-a)).eqOn_of_preconnected_of_frequently_eq
    (cutGauss_analytic ha hb) (star_slit.isPathConnected z0).isConnected.isPreconnected z0
  have near : ∀ᶠ x : ℝ in 𝓝[≠] 0, eulerIntegral a a (-a) (x:ℂ) = cutGauss a (x:ℂ) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) one_pos)] with x hx
    have small : |x|<1 := mem_ball_zero_iff.mp hx
    rw [cutGauss_eq ha hb (mem_ball_zero_iff.mpr (by simpa using small)),complexGauss_ofReal,
      ←euler_real ha hb small,eulerIntegral,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [beta_ae a a] with t ht
    have tx := (mul_le_mul_of_nonneg_left (le_abs_self x) ht.1.le).trans_lt ((mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans_lt small)
    rw [←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_cpow (by linarith : 0≤1-t*x),Real.rpow_neg (by linarith)]
    simp [one_div]
  have ti : Tendsto (fun x : ℝ ↦ (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,
      Filter.mem_of_superset self_mem_nhdsWithin fun _ ne ↦ Complex.ofReal_ne_zero.mpr ne⟩
  intro bad
  exact (near.and (ti bad)).exists.elim fun x hx ↦ hx.2 hx.1

/-- The complementary-parameter kernel at a real argument. -/
def edgeKernel (a x : ℝ) : ℝ := ∫ t : ℝ, 1/(1-t*x)^(1-a) ∂betaMeasure a (1-a)

private theorem complementary_moment {a : ℝ} (ha : 0<a) (hb : a<1) (n : ℕ) :
    beta (a+n) (1-a) / beta a (1-a) = Ring.multichoose a n := by
  induction n with
  | zero => simp [(beta_pos ha (sub_pos.mpr hb)).ne']
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc,beta_succ (by positivity) (sub_pos.mpr hb),show a+(n:ℝ)+(1-a)=n+1 by ring]
    have h := mstep a n
    rw [← ih] at h
    apply mul_left_cancel₀ (show (n+1:ℝ)≠0 by positivity)
    linear_combination (norm := (field_simp;ring)) -h

theorem edgeKernel_hasSum {a : ℝ} (ha : 0<a) (hb : a<1) {x : ℝ} (hx : |x|<1) :
    HasSum (fun n ↦ (Ring.multichoose a n*Ring.multichoose (1-a) n)*x^n) (edgeKernel a x) := by
  let μ := betaMeasure a (1-a)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta ha (sub_pos.mpr hb)
  let f (n : ℕ) (t : ℝ) := Ring.multichoose (1-a) n * (t*x)^n
  have bound (n : ℕ) : ∀ᵐ t ∂μ, ‖f n t‖ ≤ |x|^n := by
    filter_upwards [beta_ae a (1-a)] with t ht
    have hc := mrange (sub_pos.mpr hb) (by linarith : 1-a<1) n
    simp only [f,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hc.1,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (pow_nonneg (mul_nonneg ht.1.le (abs_nonneg _)) _) hc.2).trans
      (pow_le_pow_left₀ (mul_nonneg ht.1.le (abs_nonneg _)) (mul_le_of_le_one_left (abs_nonneg _) ht.2.le) n)
  have int (n : ℕ) : Integrable (f n) μ := Integrable.of_bound (by dsimp [f]; fun_prop) _ (bound n)
  have s := hasSum_integral_of_summable_integral_norm int (Summable.of_nonneg_of_le
    (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ by
      simpa using integral_mono_ae (int n).norm (integrable_const (|x|^n)) (bound n))
    (summable_geometric_of_lt_one (abs_nonneg _) hx))
  have e (n : ℕ) : ∫ t, f n t ∂μ = (Ring.multichoose a n*Ring.multichoose (1-a) n)*x^n := by
    simp only [f,mul_pow,integral_const_mul,integral_mul_const,μ,beta_moment ha (sub_pos.mpr hb),complementary_moment ha hb]
    ring
  simp_rw [e] at s
  have value : edgeKernel a x = ∫ t, (∑' n, f n t) ∂μ := by
    unfold edgeKernel
    apply integral_congr_ae
    filter_upwards [beta_ae a (1-a)] with t ht
    have tx : |t*x|<1 := by rw [abs_mul,abs_of_pos ht.1]; exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans_lt hx
    have series := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1-a)).hasSum
      (y:=t*x) (by simpa [← ENNReal.coe_one] using tx)
    have hs : HasSum (fun n ↦ f n t) (1/(1-t*x)^(1-a)) := by
      simpa [f,FormalMultilinearSeries.ofScalars_apply_eq,Ring.multichoose_eq,mul_comm] using series
    exact hs.tsum_eq.symm
  rw [value]
  exact s

/-- Symmetry in the two complementary Gauss parameters for the common
real functions parametrizing the third Schwarz edge. -/
theorem edgeKernel_complement {a : ℝ} (ha : 0<a) (hb : a<1) {x : ℝ} (hx : |x|<1) :
    edgeKernel (1-a) x = edgeKernel a x := by
  have s := edgeKernel_hasSum (sub_pos.mpr hb) (by linarith : 1-a<1) hx
  have e : 1-(1-a)=a := by ring
  simp only [e,mul_comm (Ring.multichoose (1-a) _) (Ring.multichoose a _)] at s
  exact s.unique (edgeKernel_hasSum ha hb hx)

end OggCES.CDT.Schwarz
