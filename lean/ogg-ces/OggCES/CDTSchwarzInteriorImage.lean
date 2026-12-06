import OggCES.CDTSchwarzAcross
import Mathlib.Analysis.Complex.AbsMax

/-! The Schwarz developing map on the open lower half-plane has image in
the unit disk. The two complementary periods have quotient in the first
quadrant, by an integral over two beta variables. -/

section
noncomputable section
namespace OggCES.CDT.Schwarz
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology ComplexConjugate
def period (a : ℝ) (z : ℂ) : ℂ := eulerIntegral (1-a) a (-a) z
def kernel (a : ℝ) (z : ℂ) (t : ℝ) := (1-(t:ℂ)*z)^((-a:ℝ):ℂ)

theorem kernel_int {a : ℝ} (ha : 0<a) (sa : a<1) {z : ℂ} (hz : z∈slitDomain) :
    Integrable (kernel a z) (betaMeasure (1-a) a) := by
  let _ := isProbabilityMeasureBeta (sub_pos.mpr sa) ha
  have safe (t : ℝ) (ht : t∈Icc 0 1) : 1-(t:ℂ)*z∈Complex.slitPlane := by
    change (t:ℂ)*z∈slitDomain
    simpa only [Complex.real_smul] using (star_slit.smul_mem hz ht.1 ht.2 : t • z ∈ slitDomain)
  have kc : ContinuousOn (kernel a z) (Icc 0 1) :=
    (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn.cpow_const safe
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image kc.norm
  have meas : Measurable (kernel a z) := by
    change Measurable (fun t : ℝ ↦ (1-(t:ℂ)*z)^((-a:ℝ):ℂ))
    simp only [Complex.cpow_def]
    apply Measurable.ite _ measurable_const (by fun_prop)
    exact (isClosed_eq (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) continuous_const).measurableSet
  exact Integrable.of_bound meas.aestronglyMeasurable C ((beta_ae _ _).mono fun t ht ↦
    hC ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩)

private theorem pos_int {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (int : Integrable g μ) (pos : ∀ᵐ t ∂μ, 0<g t) : 0 < ∫ t,g t ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (pos.mono fun _ h ↦ h.le) int).mpr
  have big : Function.support g ∈ ae μ := pos.mono fun _ h ↦ h.ne'
  rw [measure_congr (ae_eq_univ.mpr big),measure_univ]; norm_num

private theorem neg_im_cpow {a : ℝ} (ha : 0<a) (sa : a<1/2) {w : ℂ} (h : w.im<0) :
    0<(w^((-a:ℝ):ℂ)).re ∧ 0<(w^((-a:ℝ):ℂ)).im := by
  have ne : w≠0 := by intro e;rw [e,Complex.zero_im] at h;exact (lt_irrefl 0) h
  have argneg := Complex.arg_neg_iff.mpr h
  have theta : 0<w.arg * (-a) := mul_pos_of_neg_of_neg argneg (neg_lt_zero.mpr ha)
  have l := Complex.neg_pi_lt_arg w
  have lt : w.arg*(-a)<Real.pi/2 := by nlinarith [mul_lt_mul_of_pos_right l ha,mul_lt_mul_of_pos_left sa Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero ne,Complex.exp_re,Complex.exp_im]
  simp only [Complex.mul_im,Complex.ofReal_im,mul_zero,zero_add,Complex.ofReal_re,Complex.log_im]
  exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],lt⟩),
    mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi theta (by linarith [Real.pi_pos]))⟩

private theorem kernels_quadrant {a : ℝ} (ha : 0<a) (sa : a<1/2) {d : ℂ} (hd : 0<d.im)
    {s t : ℝ} (hs : s∈Ioo 0 1) (ht : t∈Ioo 0 1) :
    let v := kernel a d t * conj (kernel a (1-d) s)
    0<v.re ∧ 0<v.im := by
  let u : ℂ := 1-(t:ℂ)*d
  let v : ℂ := 1-(s:ℂ)*(1-d)
  have hu : u.im<0 := by simp [u]; exact mul_pos ht.1 hd
  have hv : 0<v.im := by simp [v];exact mul_pos hs.1 hd
  have hv' : (conj v).im<0 := by simpa using neg_lt_zero.mpr hv
  have hu' : (u*conj v).im<0 := by
    have im : (u*conj v).im = -d.im*(s+t*(1-s)) := by
      simp [u,v];ring
    rw [im];exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd) (add_pos hs.1 (mul_pos ht.1 (sub_pos.mpr hs.2)))
  have nu : u ≠ 0 := fun e ↦ (ne_of_lt hu) (congrArg Complex.im e)
  have nv : conj v ≠ 0 := fun e ↦ (ne_of_lt hv') (congrArg Complex.im e)
  have no : u.arg+(conj v).arg ∈ Ioc (-Real.pi) Real.pi := by
    have au := Complex.arg_neg_iff.mpr hu
    have av := Complex.arg_neg_iff.mpr hv'
    have ap := Complex.arg_neg_iff.mpr hu'
    refine ⟨?_,by linarith [Real.pi_pos]⟩
    by_contra! bad
    have angle : ((u * conj v).arg : Real.Angle) = ((u.arg + (conj v).arg + 2 * Real.pi : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, Real.Angle.coe_add,
        Complex.arg_mul_coe_angle nu nv]
    have inside : u.arg + (conj v).arg + 2 * Real.pi ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Complex.neg_pi_lt_arg u, Complex.neg_pi_lt_arg (conj v), Real.pi_pos], by linarith⟩
    have wrapped := (Complex.arg_coe_angle_toReal_eq_arg (u * conj v)).symm.trans
      ((congrArg Real.Angle.toReal angle).trans (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr inside))
    rw [wrapped] at ap
    linarith [Complex.neg_pi_lt_arg u,Complex.neg_pi_lt_arg (conj v)]
  have vn : v.arg≠Real.pi := by
    intro e
    exact hv.ne' (Complex.arg_eq_pi_iff.mp e).2
  have eqn := Complex.conj_cpow v ((-a:ℝ):ℂ) vn
  rw [Complex.conj_ofReal] at eqn
  change 0<(u^((-a:ℝ):ℂ)*conj (v^((-a:ℝ):ℂ))).re ∧ 0<(u^((-a:ℝ):ℂ)*conj (v^((-a:ℝ):ℂ))).im
  have product (c : ℂ) : (u * conj v) ^ c = u ^ c * (conj v) ^ c := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero nu nv), Complex.cpow_def_of_ne_zero nu,
      Complex.cpow_def_of_ne_zero nv, Complex.log_mul nu nv no, add_mul, Complex.exp_add]
  rw [←eqn, ← product]
  exact neg_im_cpow ha sa hu'

private theorem nonreal_slit {z : ℂ} (hne : z.im≠0) : z∈slitDomain :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using neg_ne_zero.mpr hne))

private theorem periods_quadrant {a : ℝ} (ha : 0<a) (sa : a<1/2) {d : ℂ} (hd : 0<d.im) :
    0<(period a d * conj (period a (1-d))).re ∧ 0<(period a d * conj (period a (1-d))).im := by
  let μ := betaMeasure (1-a) a
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta (by linarith) ha
  let P := period a d
  let V := kernel a (1-d)
  have iz : Integrable (kernel a d) μ := kernel_int ha (by linarith) (nonreal_slit hd.ne')
  have iv : Integrable V μ := kernel_int ha (by linarith) (nonreal_slit (by simpa using neg_ne_zero.mpr hd.ne'))
  have inner (s : ℝ) (hs : s∈Ioo 0 1) : 0<(P*conj (V s)).re ∧ 0<(P*conj (V s)).im := by
    change 0<((∫ t, kernel a d t ∂μ)*conj (V s)).re ∧ 0<((∫ t, kernel a d t ∂μ)*conj (V s)).im
    rw [←integral_mul_const]
    let int := iz.mul_const (conj (V s))
    change 0<RCLike.re (∫ t,kernel a d t*conj (V s) ∂μ) ∧ 0<RCLike.im (∫ t,kernel a d t*conj (V s) ∂μ)
    rw [←integral_re int,←integral_im int]
    exact ⟨pos_int int.re ((beta_ae _ _).mono fun t ht ↦ (kernels_quadrant ha sa hd hs ht).1),
      pos_int int.im ((beta_ae _ _).mono fun t ht ↦ (kernels_quadrant ha sa hd hs ht).2)⟩
  change 0<(P*conj (∫ t,V t ∂μ)).re ∧ 0<(P*conj (∫ t,V t ∂μ)).im
  rw [←integral_conj,←integral_const_mul]
  have hc : Integrable (fun t ↦ conj (V t)) μ := Complex.conjCLE.toContinuousLinearMap.integrable_comp iv
  have int := hc.const_mul P
  change 0<RCLike.re (∫ t,P*conj (V t) ∂μ) ∧ 0<RCLike.im (∫ t,P*conj (V t) ∂μ)
  rw [←integral_re int,←integral_im int]
  exact ⟨pos_int int.re ((beta_ae _ _).mono fun t ht ↦ (inner t ht).1),
    pos_int int.im ((beta_ae _ _).mono fun t ht ↦ (inner t ht).2)⟩

theorem complementary_integrals {a : ℝ} (ha : 0<a) (sa : a<1) :
    Set.EqOn (eulerIntegral a (1-a) (-(1-a))) (period a) slitDomain := by
  have A := eulerIntegral_analytic ha (sub_pos.mpr sa) (-(1-a))
  have B := eulerIntegral_analytic (sub_pos.mpr sa) ha (-a)
  have atq {d : ℝ} (sd : d<1) : (d:ℂ)∈slitDomain :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp;linarith))
  have use (b d : ℝ) (hd : 0<d) (sd : d<1) :
      eulerIntegral b (1-b) (-(1-b)) (d:ℂ) = (edgeKernel b d:ℂ) := by
    rw [eulerIntegral,edgeKernel,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [beta_ae b (1-b)] with t ht
    have p : 0≤1-t*d := by linarith [mul_le_of_le_one_left hd.le ht.2.le]
    rw [←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_cpow p,Real.rpow_neg p,one_div]
  let p := (1:ℝ)/2
  have pos : 0<p := by norm_num [p]
  have small : p<1 := by norm_num [p]
  change Set.EqOn _ (eulerIntegral (1-a) a (-a)) _
  apply A.eqOn_of_preconnected_of_frequently_eq B (star_slit.isPathConnected (disk_in_slit (mem_ball_self one_pos))).isConnected.isPreconnected (atq small)
  have ti : Tendsto (fun b : ℝ ↦ (b:ℂ)) (𝓝[≠] p) (𝓝[≠] (p:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto p).mono_left nhdsWithin_le_nhds,
      Filter.mem_of_superset self_mem_nhdsWithin fun _ ne ↦ fun eqn ↦ ne (Complex.ofReal_inj.mp eqn)⟩
  intro bad
  have bad' : ∀ᶠ b : ℝ in 𝓝[≠] p, eulerIntegral a (1-a) (-(1-a)) (b:ℂ)≠eulerIntegral (1-a) a (-a) (b:ℂ) := ti bad
  obtain ⟨d,ne,pd,sd⟩ := (bad'.and (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds pos small))).exists
  apply ne
  have alt := use (1-a) d pd sd
  simp only [sub_sub_cancel] at alt
  rw [use _ _ pd sd,alt,edgeKernel_complement ha sa (by rwa [abs_of_pos pd])]

theorem pars {N : ℕ} (h : 2≤N) : 0<lower N ∧ lower N<1/2 := by
  have p := inv_lt_one_of_one_lt₀ (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega))
  have q : 0<(N:ℝ)⁻¹ := by positivity
  unfold lower
  exact ⟨by linarith,by linarith⟩

theorem phases {N : ℕ} (h : 2≤N) : 0<(bankPhase (lower N)).re ∧
    bankPhase (upper N) = -conj (bankPhase (lower N)) := by
  have hp := pars h
  have rect (a : ℝ) : bankPhase a = (Real.cos (Real.pi*a):ℂ)-(Real.sin (Real.pi*a):ℂ)*Complex.I := by
    rw [bankPhase,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr one_ne_zero),Complex.log_neg_one,
      show (Real.pi:ℂ)*Complex.I*↑(-a) = ((-(Real.pi*a):ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    ring
  constructor
  · rw [rect]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,sub_zero]
    exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos,hp.1],by nlinarith [Real.pi_pos,hp.2]⟩ : 0<Real.cos (Real.pi*lower N))
  · rw [rect,rect,show Real.pi*upper N=Real.pi-Real.pi*lower N by unfold upper lower;ring,Real.cos_pi_sub,Real.sin_pi_sub]
    simp only [map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring

theorem qfacts {N : ℕ} (h : 2≤N) {z : ℂ} (hz : z.im<0) :
    let a := lower N
    let E := eulerIntegral a (1-a) (-(1-a))
    let A := E z⁻¹
    let B := E (1-z⁻¹)
    let q := bankPhase a
    B≠0 ∧ 0<(A/B).re ∧ 0<(A/B).im ∧ A+q*B≠0 := by
  let d := z⁻¹
  let a := lower N
  let A := period a d
  let B := period a (1-d)
  let q := bankPhase a
  have nz : z ≠ 0 := by intro e;rw [e,Complex.zero_im] at hz;exact (lt_irrefl 0) hz
  have dd : 0<d.im := by rw [show d=z⁻¹ by rfl,Complex.inv_im];exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr nz)
  have p := pars h
  have rr := periods_quadrant p.1 p.2 dd
  dsimp only
  rw [complementary_integrals p.1 (by linarith [p.2]) (nonreal_slit dd.ne'),complementary_integrals p.1 (by linarith [p.2]) (nonreal_slit (by simpa only [Complex.sub_im,Complex.one_im,zero_sub] using neg_ne_zero.mpr dd.ne') : 1-z⁻¹∈slitDomain)]
  change B≠0 ∧ 0<(A/B).re ∧ 0<(A/B).im ∧ A+q*B≠0
  change 0<(A*conj B).re ∧ 0<(A*conj B).im at rr
  have nb : B ≠ 0 := by intro e;simpa [e] using rr.1
  have re : 0<(A/B).re := by
    rw [Complex.div_re,←add_div]
    apply div_pos _ (Complex.normSq_pos.mpr nb)
    simpa [Complex.mul_re] using rr.1
  have im : 0<(A/B).im := by
    rw [Complex.div_im,←sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr nb)
    simpa [Complex.mul_im,sub_eq_add_neg,mul_neg,add_comm] using rr.2
  have den : A/B+q≠0 := by
    intro e
    have := congrArg Complex.re e
    simp only [Complex.add_re,Complex.zero_re] at this
    linarith [(phases h).1]
  refine ⟨nb,re,im,?_⟩
  rw [show A+q*B=(A/B+q)*B by field_simp]
  exact mul_ne_zero den nb

theorem bankChart_analytic_lower {N : ℕ} (h : 2≤N) :
    AnalyticOnNhd ℂ (bankChart N) {z : ℂ | z.im<0} := by
  intro z hz
  have hp := pars h
  have hf := eulerIntegral_analytic hp.1 (by linarith [hp.2] : 0<1-lower N) (-(1-lower N))
  have nz : z≠0 := by intro e;simp [e] at hz
  have d : 0<z⁻¹.im := by rw [Complex.inv_im];exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr nz)
  have iv : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) z := analyticAt_id.inv nz
  have A := (hf _ (nonreal_slit d.ne')).comp (f:=fun w : ℂ ↦ w⁻¹) iv
  have B := (hf _ (nonreal_slit (by simpa only [Complex.sub_im,Complex.one_im,zero_sub] using neg_ne_zero.mpr d.ne') : 1-z⁻¹∈slitDomain)).comp (f:=fun w : ℂ ↦ 1-w⁻¹) (analyticAt_const.sub iv)
  exact (A.add (analyticAt_const.mul B)).div (A.add (analyticAt_const.mul B)) (qfacts h hz).2.2.2

theorem baseSchwarz_eq_bankChart {N : ℕ} (h : 2≤N) :
    Set.EqOn (baseSchwarz N) (bankChart N) {z : ℂ | z.im<0} := by
  let U := {z : ℂ | z.im<0}
  have op : IsOpen U := isOpen_lt Complex.continuous_im continuous_const
  have A : AnalyticOnNhd ℂ (baseSchwarz N) U := by
    intro z hz
    have safe := nonreal_slit (ne_of_lt hz)
    apply (cutSchwarz_analytic h _ _).comp (f:=fun t : ℂ ↦ t^((N:ℂ)⁻¹))
      (analyticAt_id.cpow analyticAt_const (Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_lt hz))))
    change (z^((N:ℂ)⁻¹))^N∈slitDomain
    simpa only [Complex.cpow_nat_inv_pow _ (show N≠0 by omega)] using safe
  have e := eventually_nhdsWithin_iff.mp (baseSchwarz_across_bank h (show (1:ℝ)<2 by norm_num)).2
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp e
  let y : ℂ := 2-(r/2:ℝ)*Complex.I
  have inside : y∈ball (2:ℂ) r := by
    rw [mem_ball,dist_eq_norm]
    dsimp [y]
    rw [show 2-(r/2:ℝ)*Complex.I-2= -((r/2:ℝ)*Complex.I) by ring,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (half_pos rp).le]
    linarith
  have neg : y∈U := by change y.im<0;simpa [y] using neg_lt_zero.mpr (half_pos rp)
  apply A.eqOn_of_preconnected_of_eventuallyEq (bankChart_analytic_lower h)
    (convex_halfSpace_lt Complex.imLm.isLinear 0).isPreconnected neg
  filter_upwards [isOpen_ball.mem_nhds inside,op.mem_nhds neg] with w hw hn
  exact inc (by simpa using hw) hn

/-- At every point of the whole lower half-plane the actual normalized
Schwarz developing map has norm strictly less than one. -/
theorem baseSchwarz_norm_lt_one {N : ℕ} (h : 2≤N) {z : ℂ} (hz : z.im<0) : ‖baseSchwarz N z‖<1 := by
  let a := lower N
  let E := eulerIntegral a (1-a) (-(1-a))
  let A := E z⁻¹
  let B := E (1-z⁻¹)
  let q := bankPhase a
  let R := A/B
  have facts := qfacts h hz
  have nb : B≠0 := facts.1
  have rr : 0<R.re := facts.2.1
  have qr : 0<q.re := (phases h).1
  have den : R+q≠0 := by intro e;have hh := congrArg Complex.re e;rw [Complex.add_re,Complex.zero_re] at hh;linarith
  rw [baseSchwarz_eq_bankChart h hz]
  change ‖(A+bankPhase (upper N)*B)/(A+q*B)‖<1
  rw [(phases h).2,show A+(-conj q)*B=(R-conj q)*B by dsimp [R];field_simp;ring,
    show A+q*B=(R+q)*B by dsimp [R];field_simp, mul_div_mul_right _ _ nb,
    norm_div,div_lt_one (norm_pos_iff.mpr den)]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,sub_neg_eq_add]
  nlinarith [mul_pos rr qr]

theorem cutSchwarz_conj (N : ℕ) (z : ℂ) : cutSchwarz N (conj z)=conj (cutSchwarz N z) := by
  have ga (a : ℝ) (w : ℂ) : cutGauss a (conj w) = conj (cutGauss a w) := by
    rw [cutGauss,cutGauss,←integral_conj]
    apply integral_congr_ae
    exact .of_forall fun t ↦ by simp
  simp only [cutSchwarz,←map_pow,ga,map_mul,map_inv₀,Complex.conj_ofReal,map_div₀]

private theorem norm_nonreal {N : ℕ} (h : 2≤N) {w : ℂ} (hnr : (w^N).im≠0) :
    ‖cutSchwarz N w‖<1 := by
  have hn : N≠0 := by omega
  have low (z : ℂ) (hz : (z^N).im<0) : ‖cutSchwarz N z‖<1 := by
    have b := baseSchwarz_norm_lt_one h hz
    let v := (z^N)^((N:ℂ)⁻¹)
    have pw : v^N=z^N := Complex.cpow_nat_inv_pow _ hn
    have eqn := congrArg norm pw
    simp only [norm_pow] at eqn
    have nv := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).mp eqn
    change ‖cutSchwarz N v‖<1 at b
    simpa only [cutSchwarz,pw,norm_mul,nv] using b
  rcases lt_or_gt_of_ne hnr with l|l
  · exact low _ l
  · have n : ((conj w)^N).im <0 := by rw [←map_pow,Complex.conj_im];linarith
    simpa only [cutSchwarz_conj,Complex.norm_conj] using low _ n

/-- The entire cut-star Schwarz branch, including every radial symmetry
axis, takes values in the open unit disk. -/
theorem cutSchwarz_norm_lt_one {N : ℕ} (h : 2≤N) {w : ℂ} (hw : w∈starDomain N) :
    ‖cutSchwarz N w‖<1 := by
  have hn : N≠0 := by omega
  have perturb (u : ℂ) (nu : u≠0) (axis : (u^N).im=0) :
      ∃ v : ℝ→ℂ, Tendsto v (𝓝[>] 0) (𝓝 u) ∧ ∀ᶠ y in 𝓝[>] (0:ℝ), ((v y)^N).im≠0 := by
    let k := fun y : ℝ ↦ 1+(y:ℂ)*Complex.I
    let v := fun y : ℝ ↦ u*(k y)^((N:ℂ)⁻¹)
    have cv : Tendsto k (𝓝[>] 0) (𝓝 1) := by
      simpa [k] using ((show Continuous k by dsimp [k];fun_prop).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    refine ⟨v,?_,?_⟩
    · simpa [v] using (tendsto_const_nhds (x:=u)).mul ((continuousAt_cpow_const Complex.one_mem_slitPlane (b:=(N:ℂ)⁻¹)).tendsto.comp cv)
    · filter_upwards [self_mem_nhdsWithin] with y pos
      have re : (u^N).re≠0 := by intro eqn;apply pow_ne_zero N nu;exact Complex.ext (by simpa using eqn) (by simpa using axis)
      simpa [v,k,mul_pow,Complex.cpow_nat_inv_pow _ hn,Complex.mul_im,axis] using mul_ne_zero re (ne_of_gt pos)
  have weak (u : ℂ) (um : u∈starDomain N) : ‖cutSchwarz N u‖≤1 := by
    by_cases nu : u=0
    · simp [nu,cutSchwarz]
    by_cases ax : (u^N).im=0
    · obtain ⟨v,cv,ev⟩ := perturb u nu ax
      exact le_of_tendsto ((cutSchwarz_analytic h u um).continuousAt.norm.tendsto.comp cv)
        (ev.mono (fun y hy ↦ (norm_nonreal h hy).le))
    · exact (norm_nonreal h ax).le
  apply lt_of_le_of_ne (weak w hw)
  intro eqn
  have max : IsLocalMax (norm ∘ cutSchwarz N) w := by
    filter_upwards [(open_starDomain N).mem_nhds hw] with u hu
    change ‖cutSchwarz N u‖≤‖cutSchwarz N w‖
    rw [eqn];exact weak u hu
  have an := cutSchwarz_analytic h w hw
  have same := Complex.eventually_eq_of_isLocalMax_norm (Complex.analyticAt_iff_eventually_differentiableAt.mp an) max
  have deq : deriv (cutSchwarz N) w=0 := (Filter.EventuallyEq.deriv_eq (f:=fun _ ↦ cutSchwarz N w) same).trans (deriv_const _ _)
  rw [(cutSchwarz_deriv h hw).deriv] at deq
  have p := pars h
  exact div_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos h).ne'))
    (mul_ne_zero (Complex.slitPlane_ne_zero hw) (pow_ne_zero _ (cutGauss_ne_zero p.1 (by linarith [p.2]) hw))) deq

end OggCES.CDT.Schwarz
