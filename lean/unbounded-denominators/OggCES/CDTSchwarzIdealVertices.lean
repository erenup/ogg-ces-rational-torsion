module
public import OggCES.CDTSchwarzUnivalence
/-! Uniform angular cusp limits of the normalized Schwarz triangle. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology

private theorem harmonic_minorant {a : ℝ} (ha : 0<a) (sa : a<1) (n : ℕ) :
    a*(1-a)≤(n+1:ℝ)*(Ring.multichoose a (n+1)*Ring.multichoose (1-a) (n+1)) := by
  let c := fun k : ℕ ↦ Ring.multichoose a k*Ring.multichoose (1-a) k
  have step (k : ℕ) : ((k+1:ℝ)^2)*c (k+1) = ((k:ℝ)+a)*(k+1-a)*c k := by
    dsimp only [c]
    linear_combination (norm := ring) ((k+1:ℝ)*Ring.multichoose (1-a) (k+1))*(mstep a k) +
      ((k+a:ℝ)*Ring.multichoose a k)*(mstep (1-a) k)
  change _ ≤ (n+1:ℝ)*c (n+1)
  induction n with
  | zero => simp [c]
  | succ n ih =>
    let k := n+1
    have k0 : 0<(k:ℝ) := by dsimp [k];positivity
    have ck : 0≤c k := mul_nonneg (mrange ha sa _).1 (mrange (sub_pos.mpr sa) (by linarith) _).1
    have e := step k
    have cmp : (k:ℝ)*c k ≤ (k+1:ℝ)*c (k+1) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0<(k+1:ℝ))
      nlinarith [mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr sa.le)) ck]
    exact ih.trans (by simpa only [k,Nat.cast_succ] using cmp)

/-- Logarithmic divergence of the common period at its cusp, with a
positive explicit lower bound at every intermediate radius. -/
theorem edgeKernel_log_bound {a x : ℝ} (ha : 0<a) (sa : a<1) (hx : 0<x) (sx : x<1) :
    1+a*(1-a)*(-Real.log (1-x)) ≤ edgeKernel a x := by
  have small : |x|<1 := (abs_of_pos hx).trans_lt sx
  have s := edgeKernel_hasSum ha sa small
  have log := (Real.hasSum_pow_div_log_of_abs_lt_one small).mul_left (a*(1-a))
  let c := fun n : ℕ ↦ (Ring.multichoose a n*Ring.multichoose (1-a) n)*x^n
  have tail : Summable (fun n : ℕ ↦ c (n+1)) := s.summable.comp_injective Nat.succ_injective
  have minor (n : ℕ) : a*(1-a)*(x^(n+1)/(n+1)) ≤ c (n+1) := by
    have b := harmonic_minorant ha sa n
    change _ ≤ (Ring.multichoose a (n+1)*Ring.multichoose (1-a) (n+1))*x^(n+1)
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right b (pow_nonneg hx.le (n+1))]
  have cmp := log.summable.tsum_le_tsum minor tail
  rw [log.tsum_eq] at cmp
  change HasSum c (edgeKernel a x) at s
  rw [←s.tsum_eq,s.summable.tsum_eq_zero_add]
  simpa [c] using add_le_add (show (1:ℝ)≤1 by rfl) cmp

theorem edgeKernel_tendsto_top {a : ℝ} (ha : 0<a) (sa : a<1) :
    Tendsto (edgeKernel a) (𝓝[<] (1:ℝ)) atTop := by
  have t : Tendsto (fun x : ℝ ↦ 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id (x:=𝓝 (1:ℝ)) |>.mono_left nhdsWithin_le_nhds),?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr hx
  have l := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp t)
  have big := (tendsto_const_nhds (x:=(1:ℝ))).add_atTop (l.const_mul_atTop (mul_pos ha (sub_pos.mpr sa)))
  apply tendsto_atTop_mono' _ _ big
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x sx hx
  exact edgeKernel_log_bound ha sa hx sx

private theorem real_period {a d : ℝ} (hd : 0<d) (sd : d<1) :
    period a (d:ℂ) = (edgeKernel (1-a) d:ℂ) := by
  rw [period,eulerIntegral,edgeKernel,←integral_complex_ofReal,sub_sub_cancel]
  apply integral_congr_ae
  filter_upwards [beta_ae (1-a) a] with t ht
  have p : 0≤1-t*d := by linarith [mul_le_of_le_one_left hd.le ht.2.le]
  rw [←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_cpow p,Real.rpow_neg p,one_div]

private theorem angular_minorant {a : ℝ} (ha : 0<a) (sa : a<1/2) {z : ℂ} (hz : z∈slitDomain)
    (close : 0<1-‖1-z‖) (nz : z≠1) :
    Real.cos (Real.pi*a)*edgeKernel (1-a) (1-‖1-z‖) ≤ (period a z).re := by
  let μ := betaMeasure (1-a) a
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta (by linarith) ha
  let x := 1-‖1-z‖
  have sx : x<1 := by dsimp [x];linarith [norm_pos_iff.mpr (sub_ne_zero.mpr nz.symm)]
  have xsl : (x:ℂ)∈slitDomain := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp;linarith))
  have ic := kernel_int ha (by linarith) hz
  have ir := kernel_int ha (by linarith) xsl
  have pos : 0<Real.cos (Real.pi*a) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
  have comp (t : ℝ) (ht : t∈Ioo 0 1) : Real.cos (Real.pi*a)*(kernel a (x:ℂ) t).re ≤ (kernel a z t).re := by
    have rv : 0<1-t*x := by linarith [mul_le_of_le_one_left close.le ht.2.le]
    have vs : 1-(t:ℂ)*z∈Complex.slitPlane := by
      change (t:ℂ)*z∈slitDomain
      simpa only [Complex.real_smul] using (star_slit.smul_mem hz ht.1.le ht.2.le : t • z ∈ slitDomain)
    let V := 1-(t:ℂ)*z
    have nn : V≠0 := Complex.slitPlane_ne_zero vs
    have tri : ‖V‖ ≤ 1-t*x := by
      have e : V=((1-t:ℝ):ℂ)+(t:ℂ)*(1-z) := by dsimp [V];push_cast;ring
      rw [e]
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),Real.norm_of_nonneg ht.1.le]
      dsimp [x];ring_nf;exact le_rfl
    have sec : ‖V‖^(-a)*Real.cos (Real.pi*a) ≤ (V^((-a:ℝ):ℂ)).re := by
      rw [Complex.cpow_def_of_ne_zero nn,Complex.exp_re]
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,sub_zero,Complex.log_re,Complex.log_im]
      rw [←Real.rpow_def_of_pos (norm_pos_iff.mpr nn)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
      rw [←Real.cos_abs (V.arg * -a)]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos])
      rw [abs_mul,abs_neg,abs_of_pos ha]
      exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi V) ha.le
    change Real.cos (Real.pi*a)*((1-(t:ℂ)*(x:ℂ))^((-a:ℝ):ℂ)).re ≤ _
    rw [←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_cpow rv.le,Complex.ofReal_re,mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr nn) tri (neg_nonpos.mpr ha.le)) pos.le).trans sec
  have cmp := integral_mono_ae (ir.re.const_mul (Real.cos (Real.pi*a))) ic.re ((beta_ae _ _).mono comp)
  rw [integral_const_mul,integral_re ir,integral_re ic] at cmp
  change Real.cos (Real.pi*a)*(period a (x:ℂ)).re ≤ (period a z).re at cmp
  rw [real_period (a:=a) (show 0<x from close) sx,Complex.ofReal_re] at cmp
  exact cmp

/-- The complementary period tends uniformly to infinity at its singular
point along the slit domain, without a nontangential restriction. -/
theorem period_norm_at_one {a : ℝ} (ha : 0<a) (sa : a<1/2) :
    Tendsto (fun z ↦ ‖period a z‖) (𝓝[slitDomain] (1:ℂ)) atTop := by
  let l := 𝓝[slitDomain] (1:ℂ)
  let x := fun z : ℂ ↦ 1-‖1-z‖
  have cv : Tendsto x l (𝓝 1) := by
    have := (show Continuous x by dsimp [x];fun_prop).tendsto (1:ℂ)
    simpa [x,l] using this.mono_left nhdsWithin_le_nhds
  have near : Tendsto x l (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨cv,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact sub_lt_self _ (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz))
  have b := ((edgeKernel_tendsto_top (sub_pos.mpr (by linarith : a<1)) (by linarith : 1-a<1)).comp near).const_mul_atTop
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩ : 0<Real.cos (Real.pi*a))
  apply tendsto_atTop_mono' _ _ b
  filter_upwards [self_mem_nhdsWithin,cv (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))] with z hz close
  exact (angular_minorant ha sa hz close (sub_ne_zero.mp (Complex.slitPlane_ne_zero hz)).symm).trans (Complex.re_le_norm _)


private theorem regular_period_zero {a : ℝ} (ha : 0<a) (sa : a<1) :
    Tendsto (eulerIntegral a (1-a) (-(1-a))) (𝓝 0) (𝓝 1) := by
  let _ := isProbabilityMeasureBeta ha (sub_pos.mpr sa)
  have z : (0:ℂ)∈slitDomain := Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  simpa [eulerIntegral] using ((eulerIntegral_analytic ha (sub_pos.mpr sa) (-(1-a))) 0 z).continuousAt.tendsto

private theorem inverse_period_singular {a : ℝ} (ha : 0<a) (sa : a<1/2) :
    Tendsto (fun z ↦ (eulerIntegral a (1-a) (-(1-a)) z)⁻¹) (𝓝[slitDomain] (1:ℂ)) (𝓝 0) := by
  have cv := (tendsto_inv₀_cobounded (α:=ℂ)).comp (tendsto_norm_atTop_iff_cobounded.mp (period_norm_at_one ha sa))
  apply cv.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact congrArg Inv.inv (complementary_integrals ha (by linarith) hz).symm

private theorem slit_pair {z : ℂ} (hz : z.im<0) :
    z⁻¹ ∈ slitDomain ∧ 1-z⁻¹∈slitDomain := by
  have nz : z≠0 := by intro e;simp [e] at hz
  have hi : 0<(z⁻¹).im := by rw [Complex.inv_im];exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr nz)
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using neg_ne_zero.mpr hi.ne')),
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hz.ne,nz]))⟩

/-- The first cusp is an ideal vertex, uniformly over the lower half-plane. -/
theorem baseSchwarz_at_one {N : ℕ} (h : 2≤N) :
    Tendsto (baseSchwarz N) (𝓝[{z : ℂ | z.im<0}] (1:ℂ)) (𝓝 1) := by
  let l := 𝓝[{z : ℂ | z.im<0}] (1:ℂ)
  let a := lower N
  let E := eulerIntegral a (1-a) (-(1-a))
  let p := bankPhase (upper N)
  let q := bankPhase a
  have hlow : ∀ᶠ z in l, z.im<0 := self_mem_nhdsWithin
  have ht : Tendsto (fun z : ℂ ↦ z⁻¹) l (𝓝 1) := by
    simpa only [inv_one] using (continuousAt_inv₀ (one_ne_zero : (1:ℂ)≠0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={z : ℂ|z.im<0}))
  have hp := pars h
  have A := (inverse_period_singular hp.1 hp.2).comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hlow.mono fun _ hz ↦ (slit_pair hz).1⟩)
  have B := (regular_period_zero hp.1 (by linarith [hp.2])).comp (show Tendsto (fun z : ℂ ↦ 1-z⁻¹) l (𝓝 0) by simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub ht)
  have R : Tendsto (fun z : ℂ ↦ E (1-z⁻¹)*(E z⁻¹)⁻¹) l (𝓝 0) := by simpa only [E,a,Function.comp_apply,one_mul] using B.mul A
  have total := ((tendsto_const_nhds (x:=(1:ℂ))).add (R.const_mul p)).div ((tendsto_const_nhds (x:=(1:ℂ))).add (R.const_mul q)) (by simp)
  apply (show Tendsto _ l (𝓝 (1:ℂ)) by simpa only [mul_zero,add_zero,div_self (one_ne_zero : (1:ℂ)≠0)] using total).congr'
  filter_upwards [hlow] with z hz
  rw [baseSchwarz_eq_bankChart h hz]
  have facts := qfacts h hz
  have an : E z⁻¹ ≠ 0 := by intro he;have vv : 0<(E z⁻¹/E (1-z⁻¹)).re := facts.2.1;simp [he] at vv
  change (1+p*(E (1-z⁻¹)*(E z⁻¹)⁻¹))/(1+q*(E (1-z⁻¹)*(E z⁻¹)⁻¹)) = (E z⁻¹+p*E (1-z⁻¹))/(E z⁻¹+q*E (1-z⁻¹))
  conv_rhs => rw [←mul_div_mul_right _ _ (inv_ne_zero an)]
  congr 1 <;> rw [add_mul,mul_inv_cancel₀ an,mul_assoc]

/-- The asymptotic value at infinity is the other ideal vertex. -/
theorem baseSchwarz_at_infty {ι : Type*} {l : Filter ι} {f : ι→ℂ} {N : ℕ} (h : 2≤N)
    (low : ∀ᶠ i in l, (f i).im<0) (esc : Tendsto f l (Bornology.cobounded ℂ)) :
    Tendsto (fun i ↦ baseSchwarz N (f i)) l (𝓝 (bankPhase (upper N)/bankPhase (lower N))) := by
  let a := lower N
  let E := eulerIntegral a (1-a) (-(1-a))
  let p := bankPhase (upper N)
  let q := bankPhase a
  have hp := pars h
  have ht := (tendsto_inv₀_cobounded (α:=ℂ)).comp esc
  have other : Tendsto (fun i ↦ 1-(f i)⁻¹) l (𝓝 (1:ℂ)) := by simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub ht
  have B := (inverse_period_singular hp.1 hp.2).comp (tendsto_nhdsWithin_iff.mpr ⟨other,low.mono fun _ hz ↦ (slit_pair hz).2⟩)
  have A := (regular_period_zero hp.1 (by linarith [hp.2])).comp ht
  have R : Tendsto (fun i ↦ E (f i)⁻¹*(E (1-(f i)⁻¹))⁻¹) l (𝓝 0) := by simpa only [E,a,Function.comp_apply,one_mul] using A.mul B
  have qn : q≠0 := by intro he;have hh : 0<q.re := (phases h).1;simp [he] at hh
  have total := (R.add_const p).div (R.add_const q) (by simpa using qn)
  apply (show Tendsto _ l (𝓝 (p/q)) by simpa only [zero_add] using total).congr'
  filter_upwards [low] with i hz
  rw [baseSchwarz_eq_bankChart h hz]
  have bn := (qfacts h hz).1
  change E (1-(f i)⁻¹)≠0 at bn
  change (E (f i)⁻¹*(E (1-(f i)⁻¹))⁻¹+p)/(E (f i)⁻¹*(E (1-(f i)⁻¹))⁻¹+q) = (E (f i)⁻¹+p*E (1-(f i)⁻¹))/(E (f i)⁻¹+q*E (1-(f i)⁻¹))
  conv_rhs => rw [←mul_div_mul_right _ _ (inv_ne_zero bn)]
  congr 1 <;> rw [add_mul,mul_assoc,mul_inv_cancel₀ bn,mul_one]

theorem norm_infty_vertex (N : ℕ) : ‖bankPhase (upper N)/bankPhase (lower N)‖=1 := by
  rw [norm_div,bankPhase,bankPhase,Complex.norm_cpow_real,Complex.norm_cpow_real]
  simp

end OggCES.CDT.Schwarz
