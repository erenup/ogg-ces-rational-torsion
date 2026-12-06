module
public import OggCES.CDTGammaRadius
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Radial asymptotics of the actual zero-balanced hypergeometric functions
appearing in the Schwarz map of Calegari, Dimitrov and Tang, §5.1. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Real Filter Finset
open scoped Topology

def gammaAmplitude (a : ℝ) : ℝ := Gamma (2*a) / Gamma a^2

theorem amplitude_pos {a : ℝ} (ha : 0<a) : 0 < gammaAmplitude a :=
  div_pos (Gamma_pos_of_pos (by positivity)) (sq_pos_of_pos (Gamma_pos_of_pos ha))

private theorem poch (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = ∏ i ∈ range n, (a+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval,ih,prod_range_succ]

/-- The logarithmic amplitude follows directly from Euler's sequence for
Gamma and the exact coefficients of the two Gauss functions. -/
theorem coefficient_asymptotic {a : ℝ} (ha : 0<a) :
    Tendsto (fun n : ℕ ↦ (n+1:ℝ)*ordinaryHypergeometricCoefficient a a (2*a) (n+1))
      atTop (𝓝 (gammaAmplitude a)) := by
  apply ((GammaSeq_tendsto_Gamma (2*a)).div ((GammaSeq_tendsto_Gamma a).pow 2)
    (pow_ne_zero _ (Gamma_pos_of_pos ha).ne')).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  have fac : (n.factorial:ℝ) ≠ 0 := by positivity
  have prod (b : ℝ) (pos : 0<b) : 0 < ∏ i ∈ range (n+1), (b+(i:ℝ)) := by
    apply prod_pos; intro i _; positivity
  have powfac : (n:ℝ) ^ (2*a) = ((n:ℝ)^a)^2 := by rw [mul_comm (2:ℝ),Real.rpow_mul nr.le,Real.rpow_two]
  change GammaSeq (2*a) n/(GammaSeq a n)^2 = (n+1:ℝ)*_
  simp only [GammaSeq, ordinaryHypergeometricCoefficient, poch,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,powfac]
  have p1 := (prod a ha).ne'
  have p2 := (prod (2*a) (by positivity)).ne'
  have p3 := (Real.rpow_pos_of_pos nr a).ne'
  field_simp

def logWeight (n : ℕ) (x : ℝ) := x^(n+1) / (n+1)

private theorem logWeight_sum {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n ↦ logWeight n x) (-log (1-x)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hx).trans_lt h1)

private theorem logWeight_bounds {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    0 ≤ logWeight n x ∧ logWeight n x ≤ 1 := by
  unfold logWeight
  exact ⟨by positivity,(div_le_one (by positivity)).mpr ((pow_le_one₀ hx h1).trans (by have := Nat.cast_nonneg (α:=ℝ) n; linarith))⟩

private theorem log_diverges : Tendsto (fun x : ℝ ↦ -log (1-x)) (𝓝[<] 1) atTop := by
  suffices h : Tendsto (fun x : ℝ ↦ log (1-x)) (𝓝[<] 1) atBot from
    tendsto_atTop.mpr fun b ↦ (tendsto_atBot.mp h (-b)).mono fun _ hx ↦ by linarith
  apply Real.tendsto_log_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have tx : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tx
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr hx

private theorem radial_pos : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x :=
  mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))

/-- A convergent sequence has the same logarithmic mean on radii
approaching one. The finitely many exceptional coefficients contribute a
bounded numerator and the common mass is -log (1-x). -/
theorem radial_log_mean {b : ℕ → ℝ} {c : ℝ} (hc : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ (∑' n, b n * logWeight n x)/(-log (1-x))) (𝓝[<] 1) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc (ε/2) (half_pos pos))
  let u (n : ℕ) := if n ∈ range N then |b n-c| else 0
  let B := ∑ n ∈ range N, |b n-c|
  have bu : HasSum u B := by
    have h : HasSum u (∑ n ∈ range N, u n) := hasSum_sum_of_ne_finset_zero (s:=range N) (f:=u) (by intro n hn; exact ite_eq_right hn)
    convert h using 1
    exact sum_congr rfl fun n hn ↦ (ite_eq_left hn).symm
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  filter_upwards [log_diverges.eventually_gt_atTop (2*B/ε),
    radial_pos,
    self_mem_nhdsWithin] with x big hx hx1
  have x1 : x < 1 := hx1
  let w := fun n ↦ logWeight n x
  let L := -log (1-x)
  have hL : 0 < L := neg_pos.mpr (Real.log_neg (sub_pos.mpr x1) (by linarith))
  have hw : HasSum w L := logWeight_sum hx.le x1
  have bound (n : ℕ) : ‖(b n-c)*w n‖ ≤ u n + (ε/2)*w n := by
    have wn := logWeight_bounds hx.le x1.le n
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg wn.1]
    by_cases lt : n<N
    · change _ ≤ (if n ∈ range N then _ else 0) + _
      rw [ite_eq_left (mem_range.mpr lt)]
      exact (mul_le_of_le_one_right (abs_nonneg _) wn.2).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) wn.1))
    · have en : |b n-c| < ε/2 := hN n (by omega)
      simp only [u, mem_range, lt, reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_right en.le wn.1
  have upper := bu.add (hw.mul_left (ε/2))
  have se : Summable (fun n ↦ ‖(b n-c)*w n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) bound upper.summable
  have sn := se.of_norm
  have err := (norm_tsum_le_tsum_norm se).trans (se.tsum_le_tsum bound upper.summable)
  rw [upper.tsum_eq] at err
  have sum := sn.hasSum.add (hw.mul_left c)
  have eqn : (∑' n, b n*w n) = (∑' n, (b n-c)*w n)+c*L := by
    apply (sum.congr_fun (fun n ↦ by change b n*w n = (b n-c)*w n+c*w n; ring)).tsum_eq
  change |(∑' n, b n*w n)/L-c| < ε
  rw [eqn,show ((∑' n, (b n-c)*w n)+c*L)/L-c = (∑' n, (b n-c)*w n)/L by field_simp; ring,
    abs_div,abs_of_pos hL]
  apply (div_lt_iff₀ hL).mpr
  change |∑' n, (b n-c)*w n| ≤ B+(ε/2)*L at err
  have e := (div_lt_iff₀ pos).mp big
  change 2*B < L*ε at e
  linarith

def gauss (a x : ℝ) := ordinaryHypergeometric a a (2*a) x

/-- Along the positive radius the hypergeometric function has its exact
logarithmic leading term. -/
theorem gauss_radial {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ gauss a x/(-log (1-x))) (𝓝[<] 1) (𝓝 (gammaAmplitude a)) := by
  let b (n : ℕ) := (n+1:ℝ)*ordinaryHypergeometricCoefficient a a (2*a) (n+1)
  have mean := radial_log_mean (b:=b) (coefficient_asymptotic ha)
  have inv := tendsto_inv_atTop_zero.comp log_diverges
  have res := inv.add mean
  rw [zero_add] at res
  apply res.congr'
  filter_upwards [radial_pos,
    self_mem_nhdsWithin] with x hx h1
  have wh : x < 1 := h1
  have L : -log (1-x) ≠ 0 := (neg_pos.mpr (Real.log_neg (sub_pos.mpr wh) (by linarith))).ne'
  have arg : ∀ k : ℕ, (k:ℝ) ≠ -a ∧ (k:ℝ) ≠ -a ∧ (k:ℝ) ≠ -(2*a) := by intro k; have := Nat.cast_nonneg (α:=ℝ) k; grind
  have r := ordinaryHypergeometricSeries_radius_eq_one ℝ a a (2*a) arg
  have mem : x ∈ Metric.eball (0:ℝ) (ordinaryHypergeometricSeries ℝ a a (2*a)).radius := by
    rw [r,← ENNReal.coe_one,Metric.eball_coe]
    simpa [abs_of_pos hx] using wh
  have ss := ((ordinaryHypergeometricSeries ℝ a a (2*a)).hasFPowerSeriesOnBall (r ▸ zero_lt_one)).hasSum mem
  rw [ordinaryHypergeometricSeries_apply_eq'] at ss
  have sum' : Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a a (2*a) n * x^n) := ss.summable
  have tail (n : ℕ) : b n*logWeight n x = ordinaryHypergeometricCoefficient a a (2*a) (n+1)*x^(n+1) := by
    unfold b logWeight
    field_simp
  simp only [Function.comp_apply]
  rw [gauss,ordinaryHypergeometric_eq_tsum]
  change (-log (1-x))⁻¹ + (∑' n, b n*logWeight n x)/_ = (∑' n, ordinaryHypergeometricCoefficient a a (2*a) n*x^n)/_
  simp_rw [tail]
  rw [sum'.tsum_eq_zero_add]
  simp [ordinaryHypergeometricCoefficient]
  ring

theorem gauss_ratio_radial {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Tendsto (fun x : ℝ ↦ gauss a x / gauss b x) (𝓝[<] 1)
      (𝓝 (gammaAmplitude a / gammaAmplitude b)) := by
  apply ((gauss_radial ha).div (gauss_radial hb) (amplitude_pos hb).ne').congr'
  filter_upwards [self_mem_nhdsWithin, radial_pos] with x h1 hx
  have n : -log (1-x) ≠ 0 := (neg_pos.mpr (Real.log_neg (sub_pos.mpr h1) (by linarith))).ne'
  change (gauss a x / (-log (1-x))) / (gauss b x / (-log (1-x))) = gauss a x / gauss b x
  exact div_div_div_cancel_right₀ n _ _

def upper (N : ℕ) : ℝ := (1+(N:ℝ)⁻¹)/2
def lower (N : ℕ) : ℝ := (1-(N:ℝ)⁻¹)/2
def scale (N : ℕ) : ℝ := (16:ℝ)^((N:ℝ)⁻¹) * normalizedGammaFactor N

private theorem parameters {N : ℕ} (h : 2≤N) : 0<upper N ∧ 0<lower N := by
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  exact ⟨by unfold upper; positivity,div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN)) (by norm_num)⟩

theorem amplitude_ratio {N : ℕ} (h : 2≤N) :
    gammaAmplitude (upper N)/gammaAmplitude (lower N) = scale N := by
  let x := (N:ℝ)⁻¹
  have xp : 0 < x := by dsimp [x]; positivity
  have xs : x < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1<N by omega))
  have dup (t : ℝ) : Gamma ((1+t)/2) * Gamma (1+t/2) = Gamma (1+t) * (2:ℝ)^(-t) * √π := by
    convert Gamma_mul_Gamma_add_half ((1+t)/2) using 2 <;> ring_nf
  have minus := dup (-x)
  rw [neg_neg,← sub_eq_add_neg, show 1+-x/2 = 1-x/2 by ring] at minus
  have plus := dup x
  rw [Real.rpow_neg zero_le_two] at plus
  have p1 := (Gamma_pos_of_pos (show 0<1+x/2 by linarith)).ne'
  have p2 := (Gamma_pos_of_pos (show 0<1-x/2 by linarith)).ne'
  have p3 := (Gamma_pos_of_pos (show 0<1+x by linarith)).ne'
  have p4 := (Gamma_pos_of_pos (show 0<1-x by linarith)).ne'
  have p5 := (Real.rpow_pos_of_pos (by norm_num: (0:ℝ)<2) x).ne'
  have p6 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have four : (16:ℝ)^x = ((2:ℝ)^x)^4 := by
    rw [show (16:ℝ) = (2:ℝ)^(4:ℝ) by norm_num,← Real.rpow_mul zero_le_two,mul_comm,Real.rpow_mul zero_le_two]
    norm_num
  change (Gamma (2*((1+x)/2))/Gamma ((1+x)/2)^2)/(Gamma (2*((1-x)/2))/Gamma ((1-x)/2)^2) =
    (16:ℝ)^x * (Gamma (1+x/2)^2 * Gamma (1-x)/(Gamma (1-x/2)^2 * Gamma (1+x)))
  rw [show 2*((1+x)/2) = 1+x by ring,show 2*((1-x)/2) = 1-x by ring,
    (eq_div_iff p1).2 plus,(eq_div_iff p2).2 minus,four]
  field_simp

theorem scale_pos {N : ℕ} (h : 2≤N) : 0<scale N := by
  rw [← amplitude_ratio h]
  exact div_pos (amplitude_pos (parameters h).1) (amplitude_pos (parameters h).2)

def complexGauss (a : ℝ) (z : ℂ) := ordinaryHypergeometric (a:ℂ) (a:ℂ) ((2*a:ℝ):ℂ) z

private theorem poch_ofReal (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a:ℝ):ℂ) = (ascPochhammer ℂ n).eval (a:ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [ascPochhammer_succ_eval,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,ih]

theorem complexGauss_ofReal (a x : ℝ) : complexGauss a (x:ℂ) = (gauss a x:ℂ) := by
  simp only [complexGauss,gauss,ordinaryHypergeometric_eq_tsum,smul_eq_mul,Complex.ofReal_tsum]
  congr 1
  ext n
  simp [poch_ofReal]

private theorem analytic_gauss {a : ℝ} (ha : 0<a) : AnalyticAt ℂ (complexGauss a) 0 := by
  have nr (b : ℝ) (p : 0<b) (k : ℕ) : (k:ℂ) ≠ -(b:ℂ) := by
    intro e
    have t := congrArg Complex.re e
    simp at t
    have := Nat.cast_nonneg (α:=ℝ) k
    linarith
  have r := ordinaryHypergeometricSeries_radius_eq_one ℂ (a:ℂ) (a:ℂ) ((2*a:ℝ):ℂ)
    (fun k ↦ ⟨nr a ha k,nr a ha k,nr _ (by positivity) k⟩)
  exact ((ordinaryHypergeometricSeries ℂ (a:ℂ) (a:ℂ) ((2*a:ℝ):ℂ)).hasFPowerSeriesOnBall
    (r ▸ zero_lt_one)).analyticAt

/-- The hypergeometric expression of CDT (5.1.8), with its constant fixed by
its real radial boundary value. -/
def schwarz (N : ℕ) (z : ℂ) : ℂ :=
  ((scale N:ℂ)⁻¹*z) * (complexGauss (upper N) (z^N)/complexGauss (lower N) (z^N))

@[simp] theorem schwarz_zero (N : ℕ) : schwarz N 0 = 0 := by simp [schwarz]

theorem schwarz_radial {N : ℕ} (h : 2≤N) :
    Tendsto (fun x : ℝ ↦ schwarz N (x:ℂ)) (𝓝[<] 1) (𝓝 1) := by
  have nh : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have pn : Tendsto (fun x : ℝ ↦ x^N) (𝓝[<] 1) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using nh.pow N,?_⟩
    filter_upwards [radial_pos,self_mem_nhdsWithin] with x hx h1
    exact pow_lt_one₀ hx.le h1 (by omega)
  have lim := ((gauss_ratio_radial (parameters h).1 (parameters h).2).comp pn)
  rw [amplitude_ratio h] at lim
  have realLim := ((tendsto_const_nhds (x:=(scale N)⁻¹)).mul nh).mul lim
  have nz := (scale_pos h).ne'
  simp only [mul_one,inv_mul_cancel₀ nz] at realLim
  convert Complex.continuous_ofReal.continuousAt.tendsto.comp realLim using 1
  · ext x
    simp [schwarz,← Complex.ofReal_pow,complexGauss_ofReal]

theorem schwarz_deriv_zero {N : ℕ} (h : 2≤N) :
    HasStrictDerivAt (schwarz N) (scale N:ℂ)⁻¹ 0 := by
  have hn : N≠0 := by omega
  have ga (a : ℝ) (ha : 0<a) : AnalyticAt ℂ (fun z : ℂ ↦ complexGauss a (z^N)) 0 :=
    (by simpa [hn] using analytic_gauss ha : AnalyticAt ℂ (complexGauss a) ((0:ℂ)^N)).comp (f:=fun z : ℂ ↦ z^N) (analyticAt_id.pow N)
  have rat := (ga _ (parameters h).1).div (ga _ (parameters h).2) (by simp [hn,complexGauss])
  have der := ((hasStrictDerivAt_id (𝕜:=ℂ) (0:ℂ)).const_mul (scale N:ℂ)⁻¹).mul rat.hasStrictDerivAt
  change HasStrictDerivAt ((fun z : ℂ ↦ (scale N:ℂ)⁻¹*z)*
    ((fun z : ℂ ↦ complexGauss (upper N) (z^N))/(fun z : ℂ ↦ complexGauss (lower N) (z^N)))) _ 0
  simpa [hn,complexGauss] using der

/-- The actual local inverse of the radially normalized Schwarz expression.
The target germ avoids all Nth roots of unity and has the CDT scale as its
complex derivative. -/
theorem exists_inverse {N : ℕ} (h : 2≤N) : ∃ F : ℂ → ℂ,
    F 0=0 ∧ HasStrictDerivAt F (scale N:ℂ) 0 ∧
    (∀ᶠ z in 𝓝 (0:ℂ), F (schwarz N z)=z) ∧
    (∀ᶠ z in 𝓝 (0:ℂ), schwarz N (F z)=z) ∧
    (∀ᶠ z in 𝓝 (0:ℂ), F z ^ N ≠ 1) := by
  have ds := schwarz_deriv_zero h
  have ne : (scale N:ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos h).ne')
  let F := ds.localInverse _ _ _ ne
  have left : ∀ᶠ z in 𝓝 (0:ℂ), F (schwarz N z) = z := ds.eventually_left_inverse ne
  have right : ∀ᶠ z in 𝓝 (0:ℂ), schwarz N (F z) = z := by simpa using ds.eventually_right_inverse ne
  have val : F 0 = 0 := by simpa using left.self_of_nhds
  have df : HasStrictDerivAt F (scale N:ℂ) 0 := by simpa [F] using ds.to_localInverse ne
  refine ⟨F,val,df,left,right,?_⟩
  exact (df.hasDerivAt.continuousAt.pow N).eventually_ne (by simp [val,show N≠0 by omega])
end OggCES.CDT.Schwarz
