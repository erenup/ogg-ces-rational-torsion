module
public import OggCES.CDTSchwarzCut
public import Mathlib.Analysis.Analytic.Binomial
/-! Pfaff transformation on the second radial edge of the Schwarz triangle. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology
theorem mstep (a : ℝ) (n : ℕ) :
    (n+1:ℝ)*Ring.multichoose a (n+1) = (a+n)*Ring.multichoose a n := by
  have l := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a (n+1)
  have r := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [ascPochhammer_succ_right,Polynomial.smeval_mul,Polynomial.smeval_add,Polynomial.smeval_X,
    ←Polynomial.C_eq_natCast,Polynomial.smeval_C,←r] at l
  simp only [nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at l
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial:ℝ) ≠ 0)
  linear_combination l

theorem mrange {a : ℝ} (ha : 0<a) (hb : a<1) (n : ℕ) :
    0 ≤ Ring.multichoose a n ∧ Ring.multichoose a n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have r := mstep a n
    have pn : 0 < (n+1:ℝ) := by positivity
    have pa : 0 < a+(n:ℝ) := by positivity
    constructor
    · exact nonneg_of_mul_nonneg_right (r ▸ mul_nonneg pa.le ih.1) pn
    · apply le_of_mul_le_mul_left _ pn
      rw [r,mul_one]
      exact (mul_le_of_le_one_right pa.le ih.2).trans (by linarith)

private theorem mcoeff {a : ℝ} (ha : 0<a) (n : ℕ) :
    (beta (a+n) a / beta a a)*Ring.multichoose a n = coefficient a n := by
  induction n with
  | zero => simp [(beta_pos ha ha).ne',coefficient,ordinaryHypergeometricCoefficient]
  | succ n ih =>
    have n1 : 0 < (n+1:ℝ) := by positivity
    have n2 : 0 < (n+2*a:ℝ) := by positivity
    have h := mstep a n
    have e := coefficient_step ha n
    rw [←ih] at e
    rw [Nat.cast_succ,←add_assoc,beta_succ (by positivity) ha,show a+(n:ℝ)+a=n+2*a by ring]
    apply mul_left_cancel₀ (mul_pos n1 n2).ne'
    linear_combination (norm := (field_simp;ring)) -e + ((a+n)*beta (a+n) a/beta a a)*h

private theorem realGauss_sum {a : ℝ} (ha : 0<a) {x : ℝ} (hx : |x|<1) :
    HasSum (fun n ↦ coefficient a n * x^n) (gauss a x) := by
  have h := gauss_sum ha (z:=(x:ℂ)) (mem_ball_zero_iff.mpr (by simpa using hx))
  apply Complex.hasSum_ofReal.mp
  simpa [complexGauss_ofReal] using h

theorem euler_real {a : ℝ} (ha : 0<a) (hb : a<1) {x : ℝ} (hx : |x|<1) :
    (∫ t : ℝ, 1/(1-t*x)^a ∂betaMeasure a a) = gauss a x := by
  let μ := betaMeasure a a
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta ha ha
  let f (n : ℕ) (t : ℝ) := Ring.multichoose a n * (t*x)^n
  have bound (n : ℕ) : ∀ᵐ t ∂μ, ‖f n t‖ ≤ |x|^n := by
    filter_upwards [beta_ae a a] with t ht
    simp only [f,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (mrange ha hb n).1,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (pow_nonneg (mul_nonneg ht.1.le (abs_nonneg _)) _) (mrange ha hb n).2).trans
      (pow_le_pow_left₀ (mul_nonneg ht.1.le (abs_nonneg _)) (mul_le_of_le_one_left (abs_nonneg _) ht.2.le) n)
  have int (n : ℕ) : Integrable (f n) μ := Integrable.of_bound (by dsimp [f]; fun_prop) _ (bound n)
  have s := hasSum_integral_of_summable_integral_norm int (Summable.of_nonneg_of_le
    (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ by
      simpa using integral_mono_ae (int n).norm (integrable_const (|x|^n)) (bound n))
    (summable_geometric_of_lt_one (abs_nonneg _) hx))
  have e (n : ℕ) : ∫ t, f n t ∂μ = coefficient a n*x^n := by
    simp only [f,mul_pow,integral_const_mul,integral_mul_const,μ,beta_moment ha ha,←mul_assoc]
    rw [mul_comm (Ring.multichoose a n),mcoeff ha]
  simp_rw [e] at s
  rw [(realGauss_sum ha hx).unique s]
  apply integral_congr_ae
  filter_upwards [beta_ae a a] with t ht
  have tx : |t*x|<1 := by rw [abs_mul,abs_of_pos ht.1]; exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans_lt hx
  have series := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum
    (y:=t*x) (by simpa [← ENNReal.coe_one] using tx)
  have hs : HasSum (fun n ↦ f n t) (1/(1-t*x)^a) := by
    simpa [f,FormalMultilinearSeries.ofScalars_apply_eq,Ring.multichoose_eq,mul_comm] using series
  exact hs.tsum_eq.symm

private theorem beta_symm_integral (a : ℝ) (ha : 0<a) (f : ℝ → ℝ) :
    (∫ t, f (1-t) ∂betaMeasure a a) = ∫ t, f t ∂betaMeasure a a := by
  rw [beta_integral _ _ ha ha,beta_integral _ _ ha ha]
  have eqn (t : ℝ) : betaPDFReal a a (1-t) = betaPDFReal a a t := by
    by_cases h : 0<t ∧ t<1
    · simp only [betaPDFReal,ite_eq_left h,ite_eq_left (show 0<1-t ∧ 1-t<1 by constructor <;> linarith [h.1,h.2]),sub_sub_cancel]
      ring
    · simp only [betaPDFReal,ite_eq_right h,ite_eq_right (show ¬(0<1-t ∧ 1-t<1) by intro e; exact h ⟨by linarith [e.2],by linarith [e.1]⟩)]
  have ind := integral_sub_left_eq_self (μ:=volume) (fun t : ℝ ↦ betaPDFReal a a t*f t) 1
  simpa only [eqn] using ind

private theorem pfaff_small {a : ℝ} (ha : 0<a) (hb : a<1) {x : ℝ} (hx : |x|<1) (hxx : |x/(x-1)|<1) :
    gauss a x = (1/(1-x)^a)*gauss a (x/(x-1)) := by
  rw [←euler_real ha hb hx,←euler_real ha hb hxx,←integral_const_mul,
    ← beta_symm_integral _ ha (fun t : ℝ ↦ 1/(1-t*x)^a)]
  apply integral_congr_ae
  filter_upwards [beta_ae a a] with t ht
  have xpos : 0<1-x := sub_pos.mpr ((le_abs_self _).trans_lt hx)
  have den : x-1 ≠ 0 := by linarith
  have p : 0 ≤ 1-t*(x/(x-1)) := by
    have tx := (mul_le_mul_of_nonneg_left (le_abs_self (x/(x-1))) ht.1.le).trans_lt ((mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans_lt hxx)
    linarith
  change 1/(1-(1-t)*x)^a = 1/(1-x)^a * (1/(1-t*(x/(x-1)))^a)
  rw [show 1-(1-t)*x=(1-x)*(1-t*(x/(x-1))) by field_simp;ring,Real.mul_rpow xpos.le p]
  ring


private theorem pfaff_parameter {z : ℂ} (hz : z∈slitDomain) :
    z-1 ≠ 0 ∧ z/(z-1) ∈ slitDomain := by
  have ns : 1-z ≠ 0 := Complex.slitPlane_ne_zero hz
  have n : z-1≠0 := sub_ne_zero.mpr (sub_ne_zero.mp ns).symm
  refine ⟨n,?_⟩
  change 1-z/(z-1) ∈ Complex.slitPlane
  rw [show 1-z/(z-1)=(1-z)⁻¹ by field_simp;ring]
  have pos := Complex.normSq_pos.mpr ns
  rcases Complex.mem_slitPlane_iff.mp hz with h|h
  · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.inv_re]; exact div_pos h pos))
  · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [Complex.inv_im]; exact div_ne_zero (neg_ne_zero.mpr h) pos.ne'))

/-- Pfaff's continuation identity on the entire cut plane. -/
theorem cutGauss_pfaff {a : ℝ} (ha : 0<a) (hb : a<1) : Set.EqOn (cutGauss a)
    (fun z : ℂ ↦ (1/(1-z)^(a:ℂ))*cutGauss a (z/(z-1))) slitDomain := by
  have A := cutGauss_analytic ha hb
  have B : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1/(1-z)^(a:ℂ))*cutGauss a (z/(z-1))) slitDomain := by
    intro z hz
    have pf := pfaff_parameter hz
    exact (analyticAt_const.div ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hz)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hz)))).mul
      ((A _ pf.2).comp (f:=fun t : ℂ ↦ t/(t-1)) (analyticAt_id.div (analyticAt_id.sub analyticAt_const) pf.1))
  have zero : (0:ℂ)∈slitDomain := disk_in_slit (mem_ball_self one_pos)
  apply A.eqOn_of_preconnected_of_frequently_eq B (star_slit.isPathConnected zero).isConnected.isPreconnected zero
  have loc : ∀ᶠ x : ℝ in 𝓝[≠] 0, cutGauss a (x:ℂ) = (1/(1-(x:ℂ))^(a:ℂ))*cutGauss a ((x:ℂ)/(x-1)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) (show (0:ℝ)<1/4 by norm_num))] with x hx
    have small := mem_ball_zero_iff.mp hx
    rw [Real.norm_eq_abs] at small
    have sm : |x|<1 := by linarith
    have sides := abs_lt.mp small
    have s : |x/(x-1)|<1 := by rw [abs_div,div_lt_one (abs_pos.mpr (by linarith)),abs_of_neg (by linarith : x-1<0)]; linarith
    have g (y : ℝ) (sy : |y|<1) : cutGauss a (y:ℂ) = (gauss a y:ℂ) :=
      (cutGauss_eq ha hb (mem_ball_zero_iff.mpr (by simpa using sy))).trans (complexGauss_ofReal a y)
    rw [g x sm,show (x:ℂ)/((x:ℂ)-1) = ((x/(x-1):ℝ):ℂ) by push_cast; rfl,g _ s]
    simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_cpow (by linarith : 0≤1-x),Complex.ofReal_sub] using congrArg Complex.ofReal (pfaff_small ha hb sm s)
  have ti : Tendsto (fun x : ℝ ↦ (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,
      Filter.mem_of_superset self_mem_nhdsWithin fun _ ne ↦ Complex.ofReal_ne_zero.mpr ne⟩
  intro bad
  exact loc.frequently (ti.eventually bad)

/-- Parameterization of the entire second radial edge of the Schwarz
triangle, including the cusp approached at infinity. -/
theorem opposite_edge_value {N : ℕ} (h : 2≤N) {ξ : ℂ} (power : ξ^N = -1) {r : ℝ} (hr : 0≤r) :
    let w : ℝ := r/(1+r^N)^((N:ℝ)⁻¹)
    cutSchwarz N (ξ*(r:ℂ)) = ξ*schwarz N (w:ℂ) := by
  have hn : N≠0 := by omega
  have np : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  let d : ℝ := 1+r^N
  let u := r^N/d
  let w := r/d^((N:ℝ)⁻¹)
  have dp : 0<d := by dsimp [d]; positivity
  have ur : 0≤u := div_nonneg (pow_nonneg hr _) dp.le
  have ul : u<1 := (div_lt_one dp).mpr (by dsimp [d];linarith)
  have exp : (d^((N:ℝ)⁻¹))^N = d := by
    rw [←Real.rpow_natCast,←Real.rpow_mul dp.le,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),Real.rpow_one]
  have pw : w^N=u := by rw [show w^N=r^N/(d^((N:ℝ)⁻¹))^N by rw [←div_pow],exp]
  have b : (u:ℂ)∈ball 0 1 := mem_ball_zero_iff.mpr (by simpa [abs_of_nonneg ur] using ul)
  have nt : (-(r^N):ℂ) ∈ slitDomain := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [sub_neg_eq_add,Complex.add_re,Complex.one_re,←Complex.ofReal_pow,Complex.ofReal_re]
    exact dp
  have pp : (-(r^N):ℂ)/(-(r^N)-1)=(u:ℂ) := by
    change (-((r:ℂ)^N))/(-((r:ℂ)^N)-1)=((r^N/(1+r^N):ℝ):ℂ)
    push_cast
    rw [show -((r:ℂ)^N)-1 = -(1+(r:ℂ)^N) by ring,neg_div_neg_eq]
  have par (a : ℝ) (p : 0<a) (s : a<1) :
      cutGauss a (-(r^N):ℂ) = ((1/d^a:ℝ):ℂ)*complexGauss a (u:ℂ) := by
    rw [cutGauss_pfaff p s nt]
    dsimp only
    rw [pp,cutGauss_eq p s b]
    simp only [sub_neg_eq_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_cpow dp.le,
      d,Complex.ofReal_add,Complex.ofReal_pow]
  have up : 0<upper N ∧ upper N<1 := by
    have xp := inv_lt_one_of_one_lt₀ np
    have : 0<(N:ℝ)⁻¹ := by positivity
    unfold upper; constructor <;> linarith
  have lo : 0<lower N ∧ lower N<1 := by
    have xp := inv_lt_one_of_one_lt₀ np
    have : 0<(N:ℝ)⁻¹ := by positivity
    unfold lower; constructor <;> linarith
  have fac : d^(upper N)=d^(lower N)*d^((N:ℝ)⁻¹) := by
    rw [←Real.rpow_add dp]; congr 1; unfold upper lower; ring
  change cutSchwarz N (ξ*(r:ℂ)) = ξ * schwarz N (w:ℂ)
  rw [cutSchwarz,schwarz,mul_pow,power,neg_one_mul,par _ up.1 up.2,par _ lo.1 lo.2,←Complex.ofReal_pow,pw]
  change _ = ξ * (((scale N:ℂ)⁻¹*(↑(r/d^((N:ℝ)⁻¹)):ℂ))*_)
  rw [fac]
  push_cast
  have dl : (d^lower N:ℝ) ≠ 0 := (Real.rpow_pos_of_pos dp _).ne'
  have dn : (d^((N:ℝ)⁻¹):ℝ) ≠ 0 := (Real.rpow_pos_of_pos dp _).ne'
  have vg := zero_free_gauss lo.1 lo.2.le b
  field_simp [Complex.ofReal_ne_zero.mpr dl,Complex.ofReal_ne_zero.mpr dn,vg]

/-- The cusp at infinity on each opposite ray has the indicated point of
the unit circle as its limit. -/
theorem opposite_edge_limit {N : ℕ} (h : 2≤N) {ξ : ℂ} (power : ξ^N = -1) :
    Tendsto (fun r : ℝ ↦ cutSchwarz N (ξ*(r:ℂ))) atTop (𝓝 ξ) := by
  have hn : N≠0 := by omega
  have hn' : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hn
  let u := fun r : ℝ ↦ r^N/(1+r^N)
  let w := fun r : ℝ ↦ r/(1+r^N)^((N:ℝ)⁻¹)
  have id' (r : ℝ) (hr : 0<r) : w r=(u r)^((N:ℝ)⁻¹) := by
    unfold w u
    rw [Real.div_rpow (pow_nonneg hr.le _) (by positivity),←Real.rpow_natCast,←Real.rpow_mul hr.le,mul_inv_cancel₀ hn',Real.rpow_one]
  have up : Tendsto u atTop (𝓝 1) := by
    have inf : Tendsto (fun r : ℝ ↦ r^N) atTop atTop := tendsto_pow_atTop (by omega)
    have den : Tendsto (fun r : ℝ ↦ 1+r^N) atTop atTop := tendsto_const_nhds.add_atTop inf
    have lim' := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp den)
    rw [sub_zero] at lim'
    apply lim'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    change 1-(1+r^N)⁻¹ = r^N/(1+r^N)
    have dn : 0 < 1+r^N := by positivity
    field_simp
    ring
  have der := (Real.continuousAt_rpow_const 1 ((N:ℝ)⁻¹) (Or.inl one_ne_zero)).tendsto.comp up
  have lim : Tendsto w atTop (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · rw [Real.one_rpow] at der
      exact der.congr' ((eventually_gt_atTop (0:ℝ)).mono fun r hr ↦ (id' r hr).symm)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      change w r<1
      rw [id' r hr]
      have pos : 0 < 1+r^N := by positivity
      exact Real.rpow_lt_one (div_nonneg (pow_nonneg hr.le _) pos.le)
        ((div_lt_one pos).mpr (by linarith)) (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have final := (tendsto_const_nhds (x:=ξ)).mul ((schwarz_radial h).comp lim)
  rw [mul_one] at final
  exact final.congr' ((eventually_gt_atTop (0:ℝ)).mono fun r hr ↦ (opposite_edge_value h power hr.le).symm)

end OggCES.CDT.Schwarz
