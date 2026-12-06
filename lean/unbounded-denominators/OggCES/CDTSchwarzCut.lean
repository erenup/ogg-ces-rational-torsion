module
public import OggCES.CDTSchwarzEquation
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.PathConnected
/-! Stieltjes continuation of the zero-balanced Gauss functions used by CDT.
The moment measure is the distribution of the product of two independent
beta variables. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology ENNReal
private theorem beta_pdf_nonneg {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : ℝ) :
    0≤betaPDFReal a b t := by
  by_cases ht : 0<t ∧ t<1
  · exact (betaPDFReal_pos ht.1 ht.2 ha hb).le
  · simp [betaPDFReal,ht]

theorem beta_integral (a b : ℝ) (ha : 0<a) (hb : 0<b) (f : ℝ → ℝ) :
    ∫ t, f t ∂betaMeasure a b = ∫ t, betaPDFReal a b t*f t := by
  unfold betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul]
  · simp [betaPDF,beta_pdf_nonneg ha hb,smul_eq_mul]
  · exact (measurable_betaPDFReal a b).ennreal_ofReal
  · exact .of_forall fun _ ↦ ENNReal.ofReal_lt_top

theorem beta_moment {a b : ℝ} (ha : 0<a) (hb : 0<b) (n : ℕ) :
    ∫ t : ℝ, t^n ∂betaMeasure a b = beta (a+n) b / beta a b := by
  rw [beta_integral _ _ ha hb]
  have hn : 0<a+(n:ℝ) := by positivity
  let _ := isProbabilityMeasureBeta hn hb
  have one := beta_integral _ _ hn hb (fun _ ↦ (1:ℝ))
  simp at one
  have rat : (fun t : ℝ ↦ betaPDFReal a b t*t^n) =
      fun t ↦ (beta (a+n) b / beta a b)*betaPDFReal (a+n) b t := by
    ext t
    by_cases ht : 0<t ∧ t<1
    · simp only [betaPDFReal,ite_eq_left ht]
      rw [show a+n-1 = (a-1)+n by ring,Real.rpow_add ht.1,Real.rpow_natCast]
      have h := (beta_pos hn hb).ne'
      field_simp
    · simp [betaPDFReal,ht]
  rw [rat,integral_const_mul,←one,mul_one]

theorem beta_succ {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    beta (a+1) b = a/(a+b)*beta a b := by
  rw [beta,beta,show a+1+b=a+b+1 by ring,Real.Gamma_add_one ha.ne', Real.Gamma_add_one (add_pos ha hb).ne']
  have n := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have n' := (add_pos ha hb).ne'
  field_simp

theorem beta_ae (a b : ℝ) : ∀ᵐ t ∂betaMeasure a b, t∈Ioo 0 1 := by
  apply (ae_withDensity_iff (f:=betaPDF a b) (μ:=volume) (p:=fun t ↦ t ∈ Ioo 0 1) (measurable_betaPDFReal a b).ennreal_ofReal).mpr
  apply Filter.Eventually.of_forall
  intro t ht
  by_contra bad
  change ¬(0<t ∧ t<1) at bad
  exact ht (by simp [betaPDF,betaPDFReal,bad])

def gaussMeasure (a : ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ×ℝ ↦ p.1*p.2) ((betaMeasure a a).prod (betaMeasure a (1-a)))

theorem probability_gaussMeasure {a : ℝ} (ha : 0<a) (hb : a<1) : IsProbabilityMeasure (gaussMeasure a) := by
  let _ := isProbabilityMeasureBeta ha ha
  let _ := isProbabilityMeasureBeta ha (sub_pos.mpr hb)
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable (fun p : ℝ×ℝ ↦ p.1*p.2) _)).mpr inferInstance

theorem gaussMeasure_ae {a : ℝ} (ha : 0<a) (hb : a<1) : ∀ᵐ t ∂gaussMeasure a, t∈Ioo 0 1 := by
  let _ := isProbabilityMeasureBeta ha ha
  let _ := isProbabilityMeasureBeta ha (sub_pos.mpr hb)
  apply (ae_map_iff (f:=fun p : ℝ×ℝ ↦ p.1*p.2) (p:=fun t : ℝ ↦ t∈Ioo 0 1) (by fun_prop) measurableSet_Ioo).mpr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=betaMeasure a a) (ν:=betaMeasure a (1-a))).tendsto_ae (beta_ae a a),
    (Measure.quasiMeasurePreserving_snd (μ:=betaMeasure a a) (ν:=betaMeasure a (1-a))).tendsto_ae (beta_ae a (1-a))] with x hx hy
  exact ⟨mul_pos hx.1 hy.1,(mul_le_of_le_one_left hy.1.le hx.2.le).trans_lt hy.2⟩

/-- Exact moment representation of the hypergeometric coefficients. -/
theorem gauss_moment {a : ℝ} (ha : 0<a) (hb : a<1) (n : ℕ) :
    ∫ t : ℝ, t^n ∂gaussMeasure a = coefficient a n := by
  let _ := isProbabilityMeasureBeta ha ha
  let _ := isProbabilityMeasureBeta ha (sub_pos.mpr hb)
  have moments (k : ℕ) : ∫ t : ℝ, t^k ∂gaussMeasure a =
      (beta (a+k) a/beta a a)*(beta (a+k) (1-a)/beta a (1-a)) := by
    rw [gaussMeasure,integral_map (by fun_prop) (by fun_prop)]
    simp_rw [mul_pow]
    rw [integral_prod_mul (fun x : ℝ ↦ x^k) (fun y : ℝ ↦ y^k),beta_moment ha ha,beta_moment ha (sub_pos.mpr hb)]
  rw [moments]
  induction n with
  | zero =>
    simp [coefficient,ordinaryHypergeometricCoefficient,(beta_pos ha ha).ne',(beta_pos ha (sub_pos.mpr hb)).ne']
  | succ n ih =>
    have pos : 0<a+(n:ℝ) := by positivity
    have n1 : 0<(n+1:ℝ) := by positivity
    have n2 : 0<(n+2*a:ℝ) := by positivity
    rw [Nat.cast_succ,← add_assoc,beta_succ pos ha,beta_succ pos (sub_pos.mpr hb)]
    have eqn := coefficient_step ha n
    rw [← ih] at eqn
    rw [show a+n+a=(n:ℝ)+2*a by ring,show a+n+(1-a)=(n+1:ℝ) by ring]
    apply mul_left_cancel₀ (mul_pos n1 n2).ne'
    linear_combination (norm := (field_simp;ring)) -eqn

def cutGauss (a : ℝ) (z : ℂ) : ℂ := ∫ t : ℝ, (1-(t:ℂ)*z)⁻¹ ∂gaussMeasure a


def slitDomain : Set ℂ := {z | 1-z ∈ Complex.slitPlane}

theorem open_slitDomain : IsOpen slitDomain :=
  Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

theorem disk_in_slit : ball (0:ℂ) 1 ⊆ slitDomain := by
  intro z hz
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
    simp only [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm z,mem_ball_zero_iff.mp hz]))

private theorem kernel_ne {z : ℂ} (hz : z∈slitDomain) {t : ℝ} (ht : t∈Icc 0 1) :
    1-(t:ℂ)*z ≠ 0 := by
  intro e
  have eqn : (t:ℂ)*z = 1 := (sub_eq_zero.mp e).symm
  have nt : t≠0 := by intro zt; simp [zt] at eqn
  have et : z=(t⁻¹:ℝ) := by rw [Complex.ofReal_inv]; apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr nt); rw [eqn,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr nt)]
  rw [et] at hz
  change (1:ℂ)-↑(t⁻¹) ∈ Complex.slitPlane at hz
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_mem_slitPlane] at hz
  linarith [one_le_inv₀ (lt_of_le_of_ne ht.1 nt.symm) |>.2 ht.2]

theorem cutGauss_eq {a : ℝ} (ha : 0<a) (small : a<1) {z : ℂ} (hz : z∈ball 0 1) :
    cutGauss a z = complexGauss a z := by
  let μ := gaussMeasure a
  let _ : IsProbabilityMeasure μ := probability_gaussMeasure ha small
  let F (n : ℕ) (t : ℝ) : ℂ := ((t:ℂ)*z)^n
  have bound (n : ℕ) : ∀ᵐ t ∂μ, ‖F n t‖ ≤ ‖z‖^n := by
    filter_upwards [gaussMeasure_ae ha small] with t ht
    simp only [F,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    exact pow_le_pow_left₀ (mul_nonneg ht.1.le (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) ht.2.le) _
  have int (n : ℕ) : Integrable (F n) μ := Integrable.of_bound (by dsimp [F]; fun_prop) _ (bound n)
  have s := hasSum_integral_of_summable_integral_norm int (Summable.of_nonneg_of_le
    (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ by
      simpa using integral_mono_ae (int n).norm (integrable_const (‖z‖^n)) (bound n))
    (summable_geometric_of_lt_one (norm_nonneg _) (mem_ball_zero_iff.mp hz)))
  have e (n : ℕ) : ∫ t, F n t ∂μ = (coefficient a n:ℂ)*z^n := by
    simp only [F,mul_pow,←Complex.ofReal_pow,integral_mul_const,integral_complex_ofReal,μ,gauss_moment ha small]
  simp_rw [e] at s
  rw [(gauss_sum ha hz).unique s]
  apply integral_congr_ae
  filter_upwards [gaussMeasure_ae ha small] with t ht
  have sm : ‖(t:ℂ)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt (mem_ball_zero_iff.mp hz)
  exact (tsum_geometric_of_norm_lt_one sm).symm

private theorem resolvent_formula {a : ℝ} {z : ℂ} (nz : z≠0) :
    cutGauss a z = -z⁻¹*resolventTransform (gaussMeasure a) z⁻¹ := by
  rw [cutGauss,resolventTransform_apply,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  change (1-(t:ℂ)*z)⁻¹ = -z⁻¹*Ring.inverse ((t:ℂ)-z⁻¹)
  rw [Ring.inverse_eq_inv']
  change (1-(t:ℂ)*z)⁻¹ = -z⁻¹*((t:ℂ)-z⁻¹)⁻¹
  rw [show 1-(t:ℂ)*z = -((t:ℂ)-z⁻¹)*z by field_simp;ring]
  rw [mul_inv_rev,← neg_inv,mul_neg,neg_mul]

private theorem inverse_outside {a : ℝ} (ha : 0<a) (hb : a<1) {z : ℂ} (hz : z∈slitDomain) (nz : z≠0) :
    z⁻¹ ∉ algebraMap ℝ ℂ '' (gaussMeasure a).support := by
  rintro ⟨t,ht,eqn⟩
  have incl := Measure.support_subset_of_isClosed (μ:=gaussMeasure a) (t:=Icc 0 1) isClosed_Icc
    ((gaussMeasure_ae ha hb).mono (fun _ h ↦ ⟨h.1.le,h.2.le⟩))
  have := kernel_ne hz (incl ht)
  change (t:ℂ)=z⁻¹ at eqn
  exact this (by rw [eqn,inv_mul_cancel₀ nz,sub_self])

/-- The Stieltjes integral continues the actual power series across the
unit circle, throughout the entire plane cut from one to infinity. -/
theorem cutGauss_analytic {a : ℝ} (ha : 0<a) (hb : a<1) : AnalyticOnNhd ℂ (cutGauss a) slitDomain := by
  let _ := probability_gaussMeasure ha hb
  apply DifferentiableOn.analyticOnNhd _ open_slitDomain
  intro z hz
  by_cases nz : z=0
  · subst z
    apply DifferentiableAt.differentiableWithinAt
    apply (gauss_analytic_disk ha 0 (mem_ball_self one_pos)).differentiableAt.congr_of_eventuallyEq
    exact Filter.mem_of_superset (ball_mem_nhds 0 one_pos) fun _ h ↦ cutGauss_eq ha hb h
  · have an := (hasDerivAt_resolventTransform (μ:=gaussMeasure a) z⁻¹ (inverse_outside ha hb hz nz)).differentiableAt
    have iv := (differentiableAt_id (𝕜:=ℂ) (x:=z)).inv nz
    apply DifferentiableAt.differentiableWithinAt
    apply (iv.neg.mul (an.comp z iv)).congr_of_eventuallyEq
    exact Filter.mem_of_superset (isOpen_ne.mem_nhds nz) fun _ nw ↦ resolvent_formula nw


private theorem kernel_int {a : ℝ} (ha : 0<a) (hb : a<1) {z : ℂ} (hz : z∈slitDomain) :
    Integrable (fun t : ℝ ↦ (1-(t:ℂ)*z)⁻¹) (gaussMeasure a) := by
  let _ := probability_gaussMeasure ha hb
  have c : ContinuousOn (fun t : ℝ ↦ (1-(t:ℂ)*z)⁻¹) (Icc 0 1) :=
    (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀ (fun _ ht ↦ kernel_ne hz ht)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image c.norm
  exact Integrable.of_bound (by fun_prop) C ((gaussMeasure_ae ha hb).mono fun t ht ↦ hC ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩)

private theorem integral_strict {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (int : Integrable g μ) (pos : ∀ᵐ t ∂μ, 0<g t) : 0 < ∫ t,g t ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (pos.mono fun _ h ↦ h.le) int).mpr
  have big : Function.support g ∈ ae μ := pos.mono fun _ h ↦ h.ne'
  rw [measure_congr (ae_eq_univ.mpr big),measure_univ]; norm_num

/-- The continued Gauss denominator has no zeros in the entire slit plane. -/
theorem cutGauss_ne_zero {a : ℝ} (ha : 0<a) (hb : a<1) {z : ℂ} (hz : z∈slitDomain) :
    cutGauss a z ≠ 0 := by
  let _ := probability_gaussMeasure ha hb
  let K (t : ℝ) := (1-(t:ℂ)*z)⁻¹
  have int : Integrable K (gaussMeasure a) := kernel_int ha hb hz
  intro zero
  change ∫ t, K t ∂gaussMeasure a = 0 at zero
  by_cases real : z.im=0
  · have rep : z=(z.re:ℂ) := Complex.ext rfl (by simp [real])
    have lt : z.re < 1 := by
      have hz' := Complex.mem_slitPlane_iff.mp hz
      simpa [real] using (show 0<1-z.re by simpa [real] using hz')
    have pos : ∀ᵐ t ∂gaussMeasure a, 0 < (K t).re := by
      filter_upwards [gaussMeasure_ae ha hb] with t ht
      have neat : 0<1-t*z.re := sub_pos.mpr ((mul_lt_mul_of_pos_left lt ht.1).trans_le (by simpa using ht.2.le))
      change 0<((1-(t:ℂ)*z)⁻¹).re
      rw [rep,←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_inv,Complex.ofReal_re]
      exact inv_pos.mpr neat
    have eqn := congrArg Complex.re zero
    have zint : ∫ t, RCLike.re (K t) ∂gaussMeasure a=0 := (integral_re int).trans eqn
    exact (integral_strict int.re pos).ne' zint
  · have pos : ∀ᵐ t ∂gaussMeasure a, 0 < (K t).im*z.im := by
      filter_upwards [gaussMeasure_ae ha hb] with t ht
      have den := Complex.normSq_pos.mpr (kernel_ne hz ⟨ht.1.le,ht.2.le⟩)
      simp only [K,Complex.inv_im,Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_im,
        Complex.ofReal_re,zero_mul,add_zero,zero_sub,neg_neg]
      rw [div_mul_eq_mul_div, mul_assoc,←sq]
      exact div_pos (mul_pos ht.1 (sq_pos_of_ne_zero real)) den
    have eqn := congrArg Complex.im zero
    have zint : ∫ t, RCLike.im (K t) ∂gaussMeasure a=0 := (integral_im int).trans eqn
    have bad := integral_strict (int.im.mul_const z.im) pos
    rw [integral_mul_const,zint,zero_mul] at bad
    exact bad.false


theorem star_slit : StarConvex ℝ 0 slitDomain := by
  apply starConvex_zero_iff.mpr
  intro z hz t ht ht1
  have base : 1+(-z)∈Complex.slitPlane := by simpa only [←sub_eq_add_neg] using (show 1-z ∈ Complex.slitPlane from hz)
  have p := Complex.starConvex_one_slitPlane.add_smul_mem base ht ht1
  change 1-t • z ∈ Complex.slitPlane
  simpa only [smul_neg,←sub_eq_add_neg] using p

/-- The plane cut along the N outward rays from the Nth roots of unity. -/
def starDomain (N : ℕ) : Set ℂ := {z | z^N∈slitDomain}

theorem open_starDomain (N : ℕ) : IsOpen (starDomain N) :=
  open_slitDomain.preimage (continuous_id.pow N)

theorem star_starDomain (N : ℕ) : StarConvex ℝ 0 (starDomain N) := by
  apply starConvex_zero_iff.mpr
  intro z hz t ht ht1
  change (t • z)^N∈slitDomain
  have m := star_slit.smul_mem (show z^N∈slitDomain from hz) (pow_nonneg ht N) (pow_le_one₀ ht ht1)
  simpa only [Complex.real_smul,mul_pow,Complex.ofReal_pow] using m

private theorem param_cut {N : ℕ} (h : 2≤N) : (0<upper N ∧ upper N<1) ∧ (0<lower N ∧ lower N<1) := by
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have xs := inv_lt_one_of_one_lt₀ hN
  have xp : 0<(N:ℝ)⁻¹ := by positivity
  unfold upper lower
  constructor <;> constructor <;> linarith

def cutSchwarz (N : ℕ) (z : ℂ) : ℂ :=
  ((scale N:ℂ)⁻¹*z)*(cutGauss (upper N) (z^N)/cutGauss (lower N) (z^N))

theorem cutSchwarz_eq {N : ℕ} (h : 2≤N) {z : ℂ} (hz : z∈ball 0 1) :
    cutSchwarz N z=schwarz N z := by
  have s : z^N∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) (by omega))
  rw [cutSchwarz,schwarz,cutGauss_eq (param_cut h).1.1 (param_cut h).1.2 s,
    cutGauss_eq (param_cut h).2.1 (param_cut h).2.2 s]

theorem cutSchwarz_analytic {N : ℕ} (h : 2≤N) : AnalyticOnNhd ℂ (cutSchwarz N) (starDomain N) := by
  intro z hz
  have an (b : ℝ) (p : 0<b ∧ b<1) : AnalyticAt ℂ (fun t : ℂ ↦ cutGauss b (t^N)) z :=
    (cutGauss_analytic p.1 p.2 (z^N) hz).comp (f:=fun t : ℂ ↦ t^N) (analyticAt_id.pow N)
  exact (analyticAt_const.mul analyticAt_id).mul ((an _ (param_cut h).1).div
    (an _ (param_cut h).2) (cutGauss_ne_zero (param_cut h).2.1 (param_cut h).2.2 hz))

/-- Local univalence and the exact derivative on the entire cut plane. -/
theorem cutSchwarz_deriv {N : ℕ} (h : 2≤N) {z : ℂ} (hz : z∈starDomain N) :
    HasDerivAt (cutSchwarz N)
      ((scale N:ℂ)⁻¹/((1-z^N)*cutGauss (lower N) (z^N)^2)) z := by
  let f (z : ℂ) := (scale N:ℂ)⁻¹/((1-z^N)*cutGauss (lower N) (z^N)^2)
  have B := (param_cut h).2
  have an : AnalyticOnNhd ℂ f (starDomain N) := by
    intro t ht
    have v := (cutGauss_analytic B.1 B.2 (t^N) ht).comp (f:=fun t : ℂ ↦ t^N) (analyticAt_id.pow N)
    exact analyticAt_const.div ((analyticAt_const.sub (analyticAt_id.pow N)).mul (v.pow 2))
      (mul_ne_zero (Complex.slitPlane_ne_zero ht) (pow_ne_zero _ (cutGauss_ne_zero B.1 B.2 ht)))
  have zero : (0:ℂ) ∈ starDomain N := by
    change 1-(0:ℂ)^N ∈ Complex.slitPlane
    simp [show N≠0 by omega]
  have eqn := (cutSchwarz_analytic h).deriv.eqOn_of_preconnected_of_eventuallyEq an
    ((star_starDomain N).isPathConnected zero).isConnected.isPreconnected zero (by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with t ht
      have same : cutSchwarz N =ᶠ[𝓝 t] schwarz N :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds ht) (fun _ hw ↦ cutSchwarz_eq h hw)
      have pt : t^N∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp ht) (by omega))
      change deriv (cutSchwarz N) t = _
      rw [same.deriv_eq,(schwarz_deriv_disk h ht).deriv]
      simp only [f,cutGauss_eq B.1 B.2 pt])
  exact ((cutSchwarz_analytic h z hz).differentiableAt.hasDerivAt.congr_deriv (eqn hz))

end OggCES.CDT.Schwarz
