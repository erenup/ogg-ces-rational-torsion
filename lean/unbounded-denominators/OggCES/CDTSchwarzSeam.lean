module
public import OggCES.CDTSchwarzGeodesic
/-! Quantitative control of the Schwarz map at the ordinary points of a cut. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open ProbabilityTheory MeasureTheory Filter Set Metric Asymptotics
open scoped Topology NNReal

private theorem sector {a : ℝ} (ha : 0<a) (sa : a<1/2) {w : ℂ} (nw : w≠0) :
    ‖w‖^(-a)*Real.cos (Real.pi*a) ≤ (w^((-a:ℝ):ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero nw,Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,sub_zero,Complex.log_re,Complex.log_im]
  rw [←Real.rpow_def_of_pos (norm_pos_iff.mpr nw)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
  rw [←Real.cos_abs (w.arg * -a)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos])
  rw [abs_mul,abs_neg,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi w) ha.le

/-- For the lower Gauss parameter the real part is bounded away from zero
uniformly on bounded subsets of the slit plane, including points arbitrarily
close to either bank. -/
theorem cutGauss_sector_bound {a : ℝ} (ha : 0<a) (sa : a<1/2) {z : ℂ} (hz : z∈slitDomain) :
    (1+‖z‖)^(-a)*Real.cos (Real.pi*a) ≤ (cutGauss a z).re := by
  set μ := betaMeasure a a
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta ha ha
  have safe (t : ℝ) (ht : t∈Icc 0 1) : 1-(t:ℂ)*z∈Complex.slitPlane := by
    change (t:ℂ)*z∈slitDomain
    simpa only [Complex.real_smul] using (star_slit.smul_mem hz ht.1 ht.2 : t • z ∈ slitDomain)
  let K (t : ℝ) := (1-(t:ℂ)*z)^((-a:ℝ):ℂ)
  have kc : ContinuousOn K (Icc 0 1) :=
    (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn.cpow_const safe
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image kc.norm
  have meas : Measurable K := by
    simp only [K,Complex.cpow_def]
    apply Measurable.ite _ measurable_const (by fun_prop)
    exact (isClosed_eq (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) continuous_const).measurableSet
  have int : Integrable K μ := Integrable.of_bound meas.aestronglyMeasurable C
    ((beta_ae a a).mono (fun t ht ↦ hC ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩))
  rw [←eulerIntegral_eq_cutGauss ha (by linarith) hz,eulerIntegral]
  change _ ≤ RCLike.re (∫ t, K t ∂μ)
  rw [←integral_re int]
  have cmp := integral_mono_ae (integrable_const ((1+‖z‖)^(-a)*Real.cos (Real.pi*a)) (μ:=μ)) int.re (by
    filter_upwards [beta_ae a a] with t ht
    have ne := Complex.slitPlane_ne_zero (safe _ ⟨ht.1.le,ht.2.le⟩)
    refine le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr ne) ?_ (neg_nonpos.mpr ha.le)) ?_) (sector ha sa ne)
    · apply (norm_sub_le _ _).trans
      rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
      linarith [mul_le_of_le_one_left (norm_nonneg z) ht.2.le]
    · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩).le)
  simpa using cmp

/-- A locally Lipschitz holomorphic function on a lower half-ball whose
vertical traces vanish on the diameter vanishes throughout the half-ball.
Squaring the zero extension gives a holomorphic function through the seam. -/
theorem eq_zero_of_lipschitz_trace {c r : ℝ} (pr : 0<r) {f : ℂ→ℂ} {C : ℝ≥0}
    (hol : DifferentiableOn ℂ f (ball (c:ℂ) r ∩ {z : ℂ | z.im<0}))
    (lip : LipschitzOnWith C f (ball (c:ℂ) r ∩ {z : ℂ | z.im<0}))
    (trace : ∀ x : ℝ, (x:ℂ)∈ball (c:ℂ) r →
      Tendsto (fun y : ℝ ↦ f ((x:ℂ)-y*Complex.I)) (𝓝[>] 0) (𝓝 0)) :
    Set.EqOn f (fun _ ↦ 0) (ball (c:ℂ) r ∩ {z : ℂ | z.im<0}) := by
  let G := fun z : ℂ ↦ if z.im<0 then (f z)^2 else 0
  have op : IsOpen (ball (c:ℂ) r ∩ {z : ℂ | z.im<0}) := isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
  have bd (x : ℝ) (hx : (x:ℂ)∈ball (c:ℂ) r) {z : ℂ} (hz : z∈ball (c:ℂ) r ∩ {t : ℂ | t.im<0}) :
      ‖f z‖≤C*‖z-(x:ℂ)‖ := by
    have cv : Tendsto (fun y : ℝ ↦ (x:ℂ)-y*Complex.I) (𝓝[>] 0) (𝓝 (x:ℂ)) := by
      simpa using ((show Continuous (fun y : ℝ ↦ (x:ℂ)-y*Complex.I) by fun_prop).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    have l := (tendsto_const_nhds (x:=f z)).sub (trace x hx)
    have rr := (tendsto_const_nhds (x:=(C:ℝ))).mul ((tendsto_const_nhds (x:=z)).sub cv).norm
    simpa only [sub_zero] using le_of_tendsto_of_tendsto l.norm rr (by
      filter_upwards [cv (isOpen_ball.mem_nhds hx),self_mem_nhdsWithin] with y hy pos
      have mem : (x:ℂ)-y*Complex.I∈ball (c:ℂ) r ∩ {t : ℂ | t.im<0} := ⟨hy,by simpa using (neg_lt_zero.mpr pos)⟩
      exact lip.norm_sub_le hz mem)
  have loc : DifferentiableOn ℂ G (ball (c:ℂ) r) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_trichotomy z.im 0 with h|h|h
    · have m := op.mem_nhds ⟨hz,h⟩
      apply ((hol _ ⟨hz,h⟩).differentiableAt m).pow 2 |>.congr_of_eventuallyEq
      filter_upwards [m] with w hw
      exact ite_eq_left hw.2
    · lift z to ℝ using h
      have grow : G =O[𝓝 (z:ℂ)] fun w : ℂ ↦ ‖w-(z:ℂ)‖^2 := by
        apply IsBigO.of_bound ((C:ℝ)^2)
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        simp only [G]
        split_ifs with neg
        · rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (bd z hz ⟨hw,neg⟩) _
        · rw [norm_zero]; positivity
      have small := grow.trans_isLittleO ((isLittleO_norm_pow_id (E':=ℂ) one_lt_two).comp_tendsto
        (by simpa using (tendsto_id (x:=(𝓝 (z:ℂ)))).sub (tendsto_const_nhds (x:=(z:ℂ))) :
          Tendsto (fun w : ℂ ↦ w-(z:ℂ)) (𝓝 (z:ℂ)) (𝓝 0)))
      apply (HasDerivAt.differentiableAt (f':=(0:ℂ)) _)
      rw [hasDerivAt_iff_isLittleO]
      simpa [G,Function.comp_def] using small
    · apply (differentiableAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds h] with w hw
      exact ite_eq_right (not_lt_of_ge (le_of_lt hw))
  have an := loc.analyticOnNhd isOpen_ball
  let z₁ := (c:ℂ)+(r/2:ℝ)*Complex.I
  have inside : z₁∈ball (c:ℂ) r := by
    rw [mem_ball,dist_eq_norm]
    dsimp only [z₁]
    rw [add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (half_pos pr).le]
    linarith
  have up : 0<z₁.im := by simpa [z₁] using half_pos pr
  have all := an.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ ↦ (0:ℂ)) (fun _ _ ↦ analyticAt_const)
    (convex_ball (c:ℂ) r).isPreconnected inside (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds up] with w hw
      exact ite_eq_right (not_lt_of_ge (le_of_lt hw)))
  intro z hz
  have v := all hz.1
  have neg : z.im<0 := hz.2
  simpa only [G,ite_eq_left neg,sq_eq_zero_iff] using v

end OggCES.CDT.Schwarz
