import OggCES.CDTSchwarzEulerBoundary
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Evaluation on the bank of the cut by splitting the Euler integral at
its integrable interior singularity. -/

section
noncomputable section
namespace OggCES.CDT.Schwarz
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology ENNReal

private def edgeDensity (a d t : ℝ) : ℝ :=
  betaPDFReal a (1-a) t * (1/(1-t*d)^(1-a))

private def leftDensity (a d t : ℝ) : ℝ :=
  if t<d then betaPDFReal a a t*|1-t/d|^(-a) else 0

private def edgeConstant (a d : ℝ) : ℝ := d^(a-1)*(beta a (1-a)/beta a a)

private theorem density_scale {a d : ℝ} (ha : 0<a) (sa : a<1) (hd : 0<d) (sd : d<1) (t : ℝ) :
    leftDensity a d t = edgeConstant a d * edgeDensity a d (d⁻¹*t) := by
  by_cases ht : 0<t ∧ t<d
  · have u : 0<d⁻¹*t ∧ d⁻¹*t<1 := by simpa only [inv_mul_lt_iff₀ hd,mul_one] using (show 0<d⁻¹*t ∧ t<d from ⟨mul_pos (inv_pos.mpr hd) ht.1,ht.2⟩)
    have ut : d⁻¹*t*d=t := by field_simp
    have du : d*(d⁻¹*t)=t := by field_simp
    have nta : 0<1-t := by linarith [ht.2]
    have ndu : 0<1-d⁻¹*t := by linarith [u.2]
    have nda : 0<1-t/d := by rw [div_eq_inv_mul]; linarith [u.2]
    rw [leftDensity,if_pos ht.2,edgeConstant,edgeDensity,betaPDFReal,if_pos ⟨ht.1,ht.2.trans sd⟩,
      betaPDFReal,if_pos u,ut,abs_of_pos nda,show (1-a)-1 = -a by ring,
      show (1-t)^(1-a) = ((1-t)^(a-1))⁻¹ by rw [←Real.rpow_neg nta.le];congr 1;ring,
      show 1/((1-t)^(a-1))⁻¹ = (1-t)^(a-1) by simp,div_eq_inv_mul]
    have tp : t^(a-1)=d^(a-1)*(d⁻¹*t)^(a-1) := by rw [←Real.mul_rpow hd.le u.1.le,du]
    rw [tp]
    field_simp [(beta_pos ha (sub_pos.mpr sa)).ne']
  · have hu : ¬(0<d⁻¹*t ∧ d⁻¹*t<1) := by
      intro v
      apply ht
      exact ⟨(pos_of_mul_pos_right v.1 (inv_nonneg.mpr hd.le)),by simpa using (inv_mul_lt_iff₀ hd).mp v.2⟩
    simp only [edgeDensity,betaPDFReal,if_neg hu,zero_mul,mul_zero,leftDensity]
    by_cases l : t<d
    · have nt : ¬(0<t ∧ t<1) := fun q ↦ ht ⟨q.1,l⟩
      simp [l,nt]
    · simp [l]

private theorem beta_weight_integrable {a b : ℝ} (ha : 0<a) (hb : 0<b) (f : ℝ→ℝ) :
    Integrable f (betaMeasure a b) ↔ Integrable (fun t ↦ betaPDFReal a b t*f t) := by
  unfold betaMeasure betaPDF
  rw [integrable_withDensity_iff_integrable_smul' (measurable_betaPDFReal a b).ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have nn (t : ℝ) : 0≤betaPDFReal a b t := by
    by_cases h : 0<t ∧ t<1
    · exact (betaPDFReal_pos h.1 h.2 ha hb).le
    · simp [betaPDFReal,h]
  simp [nn,smul_eq_mul]

private theorem edge_density_int {a d : ℝ} (ha : 0<a) (sa : a<1) (hd : 0<d) (sd : d<1) :
    Integrable (edgeDensity a d) := by
  apply (beta_weight_integrable ha (sub_pos.mpr sa) _).mp
  let _ := isProbabilityMeasureBeta ha (sub_pos.mpr sa)
  have safe (t : ℝ) (ht : t∈Icc 0 1) : 0<1-t*d := by linarith [mul_le_of_le_one_left hd.le ht.2]
  have cont : ContinuousOn (fun t : ℝ ↦ 1/(1-t*d)^(1-a)) (Icc 0 1) := continuousOn_const.div
    ((continuous_const.sub (continuous_id.mul continuous_const)).continuousOn.rpow_const (fun t ht ↦ Or.inl (safe t ht).ne'))
    (fun t ht ↦ (Real.rpow_pos_of_pos (safe t ht) _).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image cont.norm
  have me : Measurable (fun t : ℝ ↦ 1/(1-t*d)^(1-a)) := measurable_const.div
    (((continuous_const.sub (continuous_id.mul continuous_const)).rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr sa.le))).measurable)
  apply Integrable.of_bound me.aestronglyMeasurable C
  filter_upwards [beta_ae a (1-a)] with t ht
  exact hC ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩

private theorem leftDensity_integrable {a d : ℝ} (ha : 0<a) (sa : a<1) (hd : 0<d) (sd : d<1) :
    Integrable (leftDensity a d) := by
  simp_rw [funext (density_scale ha sa hd sd)]
  exact ((integrable_comp_mul_left_iff (edgeDensity a d) (inv_ne_zero hd.ne')).mpr (edge_density_int ha sa hd sd)).const_mul _

private theorem leftDensity_integral {a d : ℝ} (ha : 0<a) (sa : a<1) (hd : 0<d) (sd : d<1) :
    (∫ t, leftDensity a d t) = (beta a (1-a)/beta a a)*d^a*edgeKernel a d := by
  simp_rw [density_scale ha sa hd sd]
  rw [integral_const_mul,Measure.integral_comp_inv_mul_left,abs_of_pos hd,smul_eq_mul,
    edgeKernel,beta_integral _ _ ha (sub_pos.mpr sa)]
  change edgeConstant a d*(d*(∫ t, edgeDensity a d t)) = _*d^a*(∫ t,edgeDensity a d t)
  rw [edgeConstant,show d^a = d^(a-1)*d by rw [←Real.rpow_add_one hd.ne'];congr 1;ring]
  ring

private theorem sym_pdf (a t : ℝ) : betaPDFReal a a (1-t)=betaPDFReal a a t := by
  by_cases h : 0<t ∧ t<1
  · simp only [betaPDFReal,if_pos h,if_pos (show 0<1-t ∧ 1-t<1 by constructor <;> linarith [h.1,h.2]),sub_sub_cancel]
    ring
  · simp only [betaPDFReal,if_neg h,if_neg (show ¬(0<1-t ∧ 1-t<1) by intro e;exact h ⟨by linarith [e.2],by linarith [e.1]⟩)]

private theorem density_split {a d : ℝ} (ha : 0<a) (hd : 0<d) (sd : d<1) (t : ℝ) :
    betaPDFReal a a t*|1-t/d|^(-a) =
      leftDensity a d t + ((1-d)/d)^(-a)*leftDensity a (1-d) (1-t) := by
  rcases lt_trichotomy t d with h|h|h
  · simp [leftDensity,h,not_lt_of_ge (by linarith : 1-d≤1-t)]
  · subst t
    simp [leftDensity,hd.ne',(neg_ne_zero.mpr ha.ne' : -a≠0)]
  · have k : 1-t<1-d := by linarith
    have s : 0<1-d := sub_pos.mpr sd
    have r : 0<1-(1-t)/(1-d) := sub_pos.mpr ((div_lt_one s).mpr k)
    have v : 1-t/d <0 := sub_neg.mpr ((one_lt_div hd).mpr h)
    rw [leftDensity,if_neg h.not_gt,leftDensity,if_pos k,zero_add,sym_pdf,abs_of_pos r,abs_of_neg v,
      show -(1-t/d)=((1-d)/d)*(1-(1-t)/(1-d)) by field_simp;ring,Real.mul_rpow (div_nonneg s.le hd.le) r.le]
    ring

private theorem singular_weight_integrable {a d : ℝ} (ha : 0<a) (sa : a<1) (hd : 0<d) (sd : d<1) :
    Integrable (fun t : ℝ ↦ |1-t/d|^(-a)) (betaMeasure a a) := by
  apply (beta_weight_integrable ha ha _).mpr
  simp_rw [density_split ha hd sd]
  exact (leftDensity_integrable ha sa hd sd).add (((integrable_comp_sub_left (leftDensity a (1-d)) 1).mpr
    (leftDensity_integrable ha sa (sub_pos.mpr sd) (by linarith))).const_mul _)

/-- Lower-bank phase, relative to the positive real part of the Euler integral. -/
def bankPhase (a : ℝ) : ℂ := (-1:ℂ)^((-a:ℝ):ℂ)

private theorem beta_complex (a b : ℝ) (ha : 0<a) (hb : 0<b) (f : ℝ→ℂ) :
    ∫ t, f t ∂betaMeasure a b = ∫ t, (betaPDFReal a b t:ℂ)*f t := by
  unfold betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have nn (t : ℝ) : 0≤betaPDFReal a b t := by
      by_cases h : 0<t ∧ t<1
      · exact (betaPDFReal_pos h.1 h.2 ha hb).le
      · simp [betaPDFReal,h]
    simp [betaPDF,nn,Complex.real_smul]
  · exact (measurable_betaPDFReal a b).ennreal_ofReal
  · exact .of_forall fun _ ↦ ENNReal.ofReal_lt_top

private theorem phase_split {a d : ℝ} (ha : 0<a) (hd : 0<d) (sd : d<1) (t : ℝ) :
    (betaPDFReal a a t:ℂ)*((1-t/d:ℝ):ℂ)^((-a:ℝ):ℂ) =
      (leftDensity a d t:ℂ)+bankPhase a*(((1-d)/d)^(-a):ℝ)*(leftDensity a (1-d) (1-t):ℂ) := by
  have eqn := congrArg Complex.ofReal (density_split ha hd sd t)
  rcases lt_trichotomy t d with h|h|h
  · have pos : 0<1-t/d := sub_pos.mpr ((div_lt_one hd).mpr h)
    simp only [leftDensity,if_pos h,if_neg (not_lt_of_ge (by linarith : 1-d≤1-t)),Complex.ofReal_zero,mul_zero,add_zero,
      abs_of_pos pos,Complex.ofReal_cpow pos.le,Complex.ofReal_mul]
  · subst t
    simp [leftDensity,hd.ne',ha.ne']
  · have neg : 1-t/d<0 := sub_neg.mpr ((one_lt_div hd).mpr h)
    have z : leftDensity a d t = 0 := by simp [leftDensity,h.not_gt]
    have rep : ((1-t/d:ℝ):ℂ) = ((|1-t/d|:ℝ):ℂ)*(-1) := by rw [abs_of_neg neg,Complex.ofReal_neg];ring
    have factor (u : ℝ) (hu : 0 < u) (s : ℂ) :
        ((u : ℂ) * (-1)) ^ s = (u : ℂ) ^ s * (-1 : ℂ) ^ s := by
      have nu : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      have nz : (-1 : ℂ) ≠ 0 := by norm_num
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero nu nz), Complex.log_ofReal_mul hu nz,
        Complex.ofReal_log hu.le, add_mul, Complex.exp_add,
        ← Complex.cpow_def_of_ne_zero nu, ← Complex.cpow_def_of_ne_zero nz]
    rw [rep,factor _ (abs_pos.mpr neg.ne),←Complex.ofReal_cpow (abs_nonneg _),z,Complex.ofReal_zero,zero_add]
    simp only [z,zero_add,Complex.ofReal_mul] at eqn
    unfold bankPhase
    linear_combination ((-1:ℂ)^((-a:ℝ):ℂ))*eqn

/-- The exact two real periods of the Euler kernel at a point on its cut. -/
theorem euler_lower_bank_value {a d : ℝ} (ha : 0<a) (sa : a<1) (hd : 0<d) (sd : d<1) :
    eulerIntegral a a (-a) ((d⁻¹:ℝ):ℂ) =
      ((beta a (1-a)/beta a a*d^a:ℝ):ℂ)*
        ((edgeKernel a d:ℂ)+bankPhase a*(edgeKernel a (1-d):ℂ)) := by
  let c := ((1-d)/d)^(-a)
  have int1 := leftDensity_integrable ha sa hd sd
  have int2 := (integrable_comp_sub_left (leftDensity a (1-d)) 1).mpr
    (leftDensity_integrable ha sa (sub_pos.mpr sd) (by linarith))
  have v1 := leftDensity_integral ha sa hd sd
  have v2 := leftDensity_integral ha sa (sub_pos.mpr sd) (by linarith)
  have rs : c*(1-d)^a = d^a := by
    dsimp [c]
    rw [Real.div_rpow (sub_nonneg.mpr sd.le) hd.le,Real.rpow_neg (sub_nonneg.mpr sd.le),Real.rpow_neg hd.le]
    field_simp [(Real.rpow_pos_of_pos (sub_pos.mpr sd) a).ne',(Real.rpow_pos_of_pos hd a).ne']
  rw [eulerIntegral,beta_complex _ _ ha ha]
  have eqn (t : ℝ) : (betaPDFReal a a t:ℂ)*(1-(t:ℂ)*(d⁻¹:ℝ))^((-a:ℝ):ℂ) =
      (leftDensity a d t:ℂ)+(bankPhase a*(c:ℂ))*(leftDensity a (1-d) (1-t):ℂ) := by
    simpa only [c,div_eq_mul_inv,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul] using phase_split ha hd sd t
  simp_rw [eqn]
  rw [integral_add int1.ofReal (int2.ofReal.const_mul _),integral_const_mul,integral_complex_ofReal,integral_complex_ofReal,integral_sub_left_eq_self,v1,v2]
  have rc := congrArg Complex.ofReal rs
  simp only [Complex.ofReal_mul] at rc
  push_cast
  linear_combination (norm := ring) (bankPhase a*((beta a (1-a):ℂ)/(beta a a:ℂ))*(edgeKernel a (1-d):ℂ))*rc

private theorem kernel_meas (z p : ℂ) (μ : Measure ℝ) : AEStronglyMeasurable
    (fun t : ℝ ↦ (1-(t:ℂ)*z)^p) μ := by
  apply Measurable.aestronglyMeasurable
  simp only [Complex.cpow_def]
  apply Measurable.ite _ measurable_const (by fun_prop)
  exact (isClosed_eq (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) continuous_const).measurableSet

/-- The actual holomorphic Gauss function tends to its finite lower-bank
value at every interior point of the cut. -/
theorem cutGauss_lower_bank {a d : ℝ} (ha : 0<a) (sa : a<1) (hd : 0<d) (sd : d<1) :
    Tendsto (fun y : ℝ ↦ cutGauss a (↑(d⁻¹)-y*Complex.I)) (𝓝[>] 0)
      (𝓝 (((beta a (1-a)/beta a a*d^a:ℝ):ℂ)*
        ((edgeKernel a d:ℂ)+bankPhase a*(edgeKernel a (1-d):ℂ)))) := by
  rw [←euler_lower_bank_value ha sa hd sd]
  let μ := betaMeasure a a
  let _ : NullSingletonClass μ := by dsimp [μ,betaMeasure]; infer_instance
  have nt : ∀ᵐ t ∂μ, t≠d := μ.ae_ne d
  let Z := fun (t y : ℝ) ↦ (1-(t:ℂ)*(↑(d⁻¹)-(y:ℂ)*Complex.I))
  have re (t y : ℝ) : (Z t y).re=1-t/d := by
    simp only [Z,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_sub,add_zero,mul_one,div_eq_mul_inv]
  have im (t y : ℝ) : (Z t y).im=t*y := by simp [Z]
  have cv : Tendsto (fun y : ℝ ↦ eulerIntegral a a (-a) (↑(d⁻¹)-y*Complex.I)) (𝓝[>] (0:ℝ))
      (𝓝 (eulerIntegral a a (-a) (↑(d⁻¹)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun t : ℝ ↦ |1-t/d|^(-a))
    · exact .of_forall fun y ↦ kernel_meas _ _ _
    · apply Filter.Eventually.of_forall
      intro y
      filter_upwards [nt] with t h
      change ‖Z t y ^ ((-a:ℝ):ℂ)‖ ≤ |1-t/d|^(-a)
      rw [Complex.norm_cpow_real]
      apply Real.rpow_le_rpow_of_nonpos _ _ (neg_nonpos.mpr ha.le)
      · apply abs_pos.mpr
        intro zero
        apply h
        exact (div_eq_one_iff_eq hd.ne').mp (sub_eq_zero.mp zero).symm
      · simpa only [re] using Complex.abs_re_le_norm (Z t y)
    · exact singular_weight_integrable ha sa hd sd
    · filter_upwards [beta_ae a a,nt] with t ht ne
      let x₀ := Z t 0
      have nc : x₀ ≠ 0 := by
        intro e
        apply ne
        exact (div_eq_one_iff_eq hd.ne').mp (sub_eq_zero.mp (by simpa only [x₀,re,Complex.zero_re] using congrArg Complex.re e)).symm
      have ti : Tendsto (Z t) (𝓝[>] 0) (𝓝 x₀) :=
        (show Continuous (Z t) by dsimp [Z]; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have cl : Tendsto (fun y ↦ Complex.log (Z t y)) (𝓝[>] 0) (𝓝 (Complex.log x₀)) := by
        rcases lt_or_gt_of_ne ne with lt|lt
        · have safe : x₀ ∈ Complex.slitPlane := Or.inl (by change 0<(Z t 0).re; rw [re];exact sub_pos.mpr ((div_lt_one hd).mpr lt))
          exact (continuousAt_clog safe).tendsto.comp ti
        · apply (Complex.continuousWithinAt_log_of_re_neg_of_im_zero _ _).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨ti,?_⟩)
          · change (Z t 0).re<0
            rw [re];exact sub_neg.mpr ((one_lt_div hd).mpr lt)
          · change (Z t 0).im=0
            rw [im,mul_zero]
          · filter_upwards [self_mem_nhdsWithin] with y hy
            rw [im];exact mul_nonneg ht.1.le (le_of_lt hy)
      have ti' := Complex.continuous_exp.continuousAt.tendsto.comp (cl.mul (tendsto_const_nhds (x:=((-a:ℝ):ℂ))))
      have lim : Tendsto (fun y ↦ (Z t y)^((-a:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (x₀^((-a:ℝ):ℂ))) := by
        rw [Complex.cpow_def_of_ne_zero nc]
        apply ti'.congr'
        filter_upwards [ti.eventually_ne nc] with y h
        exact (Complex.cpow_def_of_ne_zero h _).symm
      simpa [Z,x₀] using lim
  apply cv.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply eulerIntegral_eq_cutGauss ha sa
  apply Complex.mem_slitPlane_iff.mpr
  right
  simpa using (ne_of_gt hy)

end OggCES.CDT.Schwarz
