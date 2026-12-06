module
public import OggCES.CDTSchwarzInteriorImage
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Univalence of the Schwarz developing function on its fundamental sector. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology ComplexConjugate

private theorem arg_pos {v : ℂ} (h : 0<v.im) : 0<v.arg :=
  lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) (fun e ↦ h.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)

private theorem kernel_angle {x : ℂ} (hx : x.im<0) {t : ℝ} (ht : t∈Ioo 0 1) :
    0<(1-(t:ℂ)*x).arg ∧ (1-(t:ℂ)*x).arg < (1-x).arg := by
  let U := 1-x
  let V := 1-(t:ℂ)*x
  have ui : 0<U.im := by simpa [U] using neg_pos.mpr hx
  have vi : 0<V.im := by simpa [V] using mul_neg_of_pos_of_neg ht.1 hx
  have pi : 0<(U*conj V).im := by
    have eqn : (U*conj V).im = (-x.im)*(1-t) := by simp [U,V];ring
    rw [eqn];exact mul_pos (neg_pos.mpr hx) (sub_pos.mpr ht.2)
  have au := arg_pos ui
  have av := arg_pos vi
  have lt := Complex.arg_lt_pi_iff.mpr (Or.inr vi.ne')
  have lt' := Complex.arg_lt_pi_iff.mpr (Or.inr ui.ne')
  have comp := Complex.arg_conj V
  rw [ite_eq_right lt.ne] at comp
  have sum : U.arg+(conj V).arg ∈ Ioc (-Real.pi) Real.pi := by rw [comp]; constructor <;> linarith [Real.pi_pos]
  have pp := arg_pos pi
  rw [Complex.arg_mul (by intro e;simp [e] at ui) (by intro e;have av' := congrArg Complex.im e;simp at av';linarith) sum,comp] at pp
  exact ⟨av,by change V.arg<U.arg;linarith⟩

private theorem pos_int {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (int : Integrable g μ) (pos : ∀ᵐ t ∂μ, 0<g t) : 0 < ∫ t,g t ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (pos.mono fun _ h ↦ h.le) int).mpr
  have big : Function.support g ∈ ae μ := pos.mono fun _ h ↦ h.ne'
  rw [measure_congr (ae_eq_univ.mpr big),measure_univ];norm_num

private theorem positive_ode_denominator {a : ℝ} (ha : 0<a) (sa : a<1/2) {x : ℂ} (hx : x.im<0) :
    0<((1-x)*cutGauss a x^2).im := by
  let U := 1-x
  let θ := U.arg
  let b := Complex.exp ((θ/2:ℝ)*Complex.I)
  let K := fun t : ℝ ↦ b*((1-(t:ℂ)*x)^((-a:ℝ):ℂ))
  have zero : 0<U.im := by simpa [U] using neg_pos.mpr hx
  have tpos : 0<θ := arg_pos zero
  have tlt : θ<Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr zero.ne')
  have st : x∈slitDomain := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hx.ne]))
  have safe (t : ℝ) (ht : t∈Icc 0 1) : 1-(t:ℂ)*x∈Complex.slitPlane := by
    change (t:ℂ)*x∈slitDomain
    simpa only [Complex.real_smul] using (star_slit.smul_mem st ht.1 ht.2 : t • x ∈ slitDomain)
  have kp (t : ℝ) (ht : t∈Ioo 0 1) : 0<(K t).re ∧ 0<(K t).im := by
    let V := 1-(t:ℂ)*x
    have nv : V≠0 := Complex.slitPlane_ne_zero (safe t ⟨ht.1.le,ht.2.le⟩)
    have t1 := kernel_angle hx ht
    have a1 : 0<V.arg := t1.1
    have a2 : V.arg<θ := t1.2
    have p : 0<θ/2+V.arg*(-a) := by nlinarith [mul_lt_mul_of_pos_right a2 ha,mul_lt_mul_of_pos_left sa tpos]
    have s : θ/2+V.arg*(-a)<Real.pi/2 := by nlinarith [mul_pos a1 ha]
    change 0<(b*V^((-a:ℝ):ℂ)).re ∧ 0<(b*V^((-a:ℝ):ℂ)).im
    dsimp only [b]
    rw [Complex.cpow_def_of_ne_zero nv,←Complex.exp_add,Complex.exp_re,Complex.exp_im]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,zero_mul,
      add_zero,mul_zero,zero_add,Complex.log_im]
    exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],s⟩),
      mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi p (by linarith [Real.pi_pos]))⟩
  let μ := betaMeasure a a
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta ha ha
  have kc : ContinuousOn K (Icc 0 1) := continuousOn_const.mul
    ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn.cpow_const safe)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image kc.norm
  have meas : Measurable K := by
    dsimp [K]
    apply measurable_const.mul
    simp only [Complex.cpow_def]
    apply Measurable.ite _ measurable_const (by fun_prop)
    exact (isClosed_eq (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) continuous_const).measurableSet
  have int : Integrable K μ := Integrable.of_bound meas.aestronglyMeasurable C
    ((beta_ae _ _).mono fun t ht ↦ hC ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩)
  have eqn : b*cutGauss a x = ∫ t,K t ∂μ := by rw [←eulerIntegral_eq_cutGauss ha (by linarith) st,eulerIntegral,←integral_const_mul]
  have re : 0<(b*cutGauss a x).re := by
    rw [eqn]
    change 0<RCLike.re (∫ t,K t ∂μ)
    rw [←integral_re int]
    exact pos_int int.re ((beta_ae _ _).mono fun t ht ↦ (kp t ht).1)
  have im : 0<(b*cutGauss a x).im := by
    rw [eqn]
    change 0<RCLike.im (∫ t,K t ∂μ)
    rw [←integral_im int]
    exact pos_int int.im ((beta_ae _ _).mono fun t ht ↦ (kp t ht).2)
  have phase : (‖U‖:ℂ)*b^2=U := by
    dsimp only [b]
    rw [sq,←Complex.exp_add,show ((θ/2:ℝ):ℂ)*Complex.I+((θ/2:ℝ):ℂ)*Complex.I = (U.arg:ℂ)*Complex.I by dsimp only [θ];push_cast;ring]
    exact Complex.norm_mul_exp_arg_mul_I _
  change 0<(U*cutGauss a x^2).im
  rw [←phase,show (‖U‖:ℂ)*b^2*cutGauss a x^2=(‖U‖:ℂ)*(b*cutGauss a x)^2 by ring,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,sq,Complex.mul_im]
  exact mul_pos (norm_pos_iff.mpr (by intro e;simp [e] at zero)) (add_pos (mul_pos re im) (mul_pos im re))

/-- The derivative points strictly into the lower half-plane throughout
each sector above the lower half-plane of the Gauss parameter. -/
theorem cutSchwarz_deriv_im_neg {N : ℕ} (h : 2≤N) {w : ℂ} (hw : (w^N).im<0) :
    (deriv (cutSchwarz N) w).im<0 := by
  have ni := inv_lt_one_of_one_lt₀ (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega))
  have zp : 0<(N:ℝ)⁻¹ := by positivity
  have pa : 0<lower N := by unfold lower;linarith
  have sa : lower N<1/2 := by unfold lower;linarith
  have m : w∈starDomain N := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hw.ne]))
  have pos := positive_ode_denominator pa sa hw
  let d := (1-w^N)*cutGauss (lower N) (w^N)^2
  have nd : d≠0 := by intro e;change 0<d.im at pos;rw [e,Complex.zero_im] at pos;exact (lt_irrefl 0) pos
  rw [(cutSchwarz_deriv h m).deriv]
  change (((scale N:ℂ)⁻¹)/d).im<0
  rw [←Complex.ofReal_inv,div_eq_mul_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.inv_im]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (scale_pos h)) (div_neg_of_neg_of_pos (neg_lt_zero.mpr pos) (Complex.normSq_pos.mpr nd))

/-- The strict derivative half-plane criterion gives univalence on each
convex subdomain on which the Gauss parameter has negative imaginary part. -/
theorem cutSchwarz_injOn_convex {N : ℕ} (h : 2≤N) {U : Set ℂ} (cv : Convex ℝ U)
    (inside : ∀ w∈U, (w^N).im<0) : U.InjOn (cutSchwarz N) := by
  intro x hx y hy eqn
  by_contra ne
  let v := y-x
  have nv : v≠0 := sub_ne_zero.mpr (Ne.symm ne)
  let g := fun t : ℝ ↦ (Complex.I*cutSchwarz N (x+(t:ℂ)*v)/v).re
  have step (t : ℝ) (ht : t∈Icc 0 1) :
      HasDerivAt g (-(deriv (cutSchwarz N) (x+(t:ℂ)*v)).im) t ∧ 0 < -(deriv (cutSchwarz N) (x+(t:ℂ)*v)).im := by
    have mem : x+(t:ℂ)*v ∈ U := by
      convert cv.lineMap_mem hx hy ht using 1
      simp [AffineMap.lineMap_apply,Complex.real_smul,v];ring
    have hn := inside _ mem
    have m : x+(t:ℂ)*v∈starDomain N := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hn.ne]))
    have der := (cutSchwarz_analytic h _ m).differentiableAt.hasDerivAt
    have arg := (hasDerivAt_const (t:ℂ) x).add ((hasDerivAt_id (t:ℂ)).mul_const v)
    have c := ((der.comp (t:ℂ) arg).const_mul Complex.I).div_const v
    apply And.intro _ (neg_pos.mpr (cutSchwarz_deriv_im_neg h hn))
    apply c.real_of_complex.congr_deriv
    simp only [zero_add,one_mul,←mul_assoc,mul_div_cancel_right₀ _ nv,Complex.mul_re,Complex.I_re,zero_mul,Complex.I_im,zero_sub]
  have mono : StrictMonoOn g (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht ↦ (step t ht).1.continuousAt.continuousWithinAt) (fun t ht ↦ by
      have mem := interior_subset ht
      rw [(step t mem).1.deriv]
      exact (step t mem).2)
  have pair := mono (show (0:ℝ)∈Icc 0 1 by simp) (show (1:ℝ)∈Icc 0 1 by simp) zero_lt_one
  simp [g,v,eqn] at pair

/-- One fundamental sector, bounded by the positive real ray and the ray
at angle -π/N. -/
def fundamentalSector (N : ℕ) : Set ℂ :=
  {z : ℂ | z.im<0} ∩ {z : ℂ | 0<(z*Complex.exp (((Real.pi/(N:ℝ):ℝ):ℂ)*Complex.I)).im}

theorem sector_convex (N : ℕ) : Convex ℝ (fundamentalSector N) := by
  apply (convex_halfSpace_lt Complex.imLm.isLinear 0).inter
  apply convex_halfSpace_gt _ 0
  constructor
  · intro z w
    simp [add_mul]
  · intro r z
    simp only [Complex.real_smul,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,smul_eq_mul]
    ring

theorem sector_im_pow_neg {N : ℕ} (h : 2≤N) {z : ℂ} (hz : z∈fundamentalSector N) : (z^N).im<0 := by
  have nn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  let θ := Real.pi/(N:ℝ)
  have np : 0<(N:ℝ) := zero_lt_one.trans nn
  have θpos : 0<θ := div_pos Real.pi_pos np
  have θpi : θ<Real.pi := div_lt_self Real.pi_pos nn
  let rot := Complex.exp ((θ:ℂ)*Complex.I)
  have zlow := Complex.arg_neg_iff.mpr hz.1
  have wpos := arg_pos hz.2
  change 0<(z*rot).arg at wpos
  have e : rot.arg=θ := by
    dsimp only [rot];rw [Complex.arg_exp_mul_I,toIocMod_eq_self]
    exact ⟨by linarith [Real.pi_pos],by linarith⟩
  have nnz : z≠0 := by intro k;have l : z.im<0 := hz.1;rw [k,Complex.zero_im] at l;exact (lt_irrefl 0) l
  have bet : z.arg+rot.arg ∈ Ioc (-Real.pi) Real.pi := by rw [e];constructor <;> linarith [Complex.neg_pi_lt_arg z]
  rw [Complex.arg_mul nnz (Complex.exp_ne_zero _) bet,e] at wpos
  have amin : -Real.pi<(N:ℝ)*z.arg := by
    have p : θ*(N:ℝ)=Real.pi := div_mul_cancel₀ _ np.ne'
    nlinarith [mul_pos np wpos]
  have atop : (N:ℝ)*z.arg<0 := mul_neg_of_pos_of_neg np zlow
  rw [←Complex.cpow_natCast,Complex.cpow_def_of_ne_zero nnz,Complex.exp_im]
  simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,mul_zero,zero_add,Complex.log_im]
  apply mul_neg_of_pos_of_neg (Real.exp_pos _)
  rw [mul_comm]
  exact Real.sin_neg_of_neg_of_neg_pi_lt atop amin

/-- The actual Schwarz developing map is one-to-one on its full
fundamental sector at every level N≥2. -/
theorem fundamental_univalence {N : ℕ} (h : 2≤N) : Set.InjOn (cutSchwarz N) (fundamentalSector N) :=
  cutSchwarz_injOn_convex h (sector_convex N) (fun _ hz ↦ sector_im_pow_neg h hz)

end OggCES.CDT.Schwarz
