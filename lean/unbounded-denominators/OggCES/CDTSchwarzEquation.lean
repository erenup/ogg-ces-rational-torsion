module
public import OggCES.CDTSchwarzGamma
public import OggCES.BoundedGermCDT
public import OggCES.JFourierBridge

/-! Euler equations and their Wronskian for the actual Gauss functions in
the inverse Schwarz map of CDT, §5.1. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open OggCES.J0 Metric PowerSeries Filter Function
open scoped Topology
local notation "D" => ball (0:ℂ) 1

def coefficient (a : ℝ) (n : ℕ) : ℝ := ordinaryHypergeometricCoefficient a a (2*a) n

private theorem poch_pos {a : ℝ} (ha : 0<a) (n : ℕ) : 0<(ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

theorem coefficient_pos {a : ℝ} (ha : 0<a) (n : ℕ) : 0<coefficient a n := by
  unfold coefficient ordinaryHypergeometricCoefficient
  exact mul_pos (mul_pos (mul_pos (by positivity) (poch_pos ha _)) (poch_pos ha _))
    (inv_pos.mpr (poch_pos (by positivity) _))

theorem coefficient_step {a : ℝ} (ha : 0<a) (n : ℕ) :
    (n+1:ℝ)*(n+2*a)*coefficient a (n+1) = (n+a)^2*coefficient a n := by
  have h := (poch_pos (show 0<2*a by positivity) n).ne'
  have hn : (n.factorial:ℝ)≠0 := by positivity
  have n1 : 0 < (n:ℝ)+1 := by positivity
  have n2 : 0 < 2*a+(n:ℝ) := by positivity
  simp only [coefficient, ordinaryHypergeometricCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

private theorem gauss_ball {a : ℝ} (ha : 0<a) : HasFPowerSeriesOnBall (complexGauss a)
    (ordinaryHypergeometricSeries ℂ (a:ℂ) (a:ℂ) ((2*a:ℝ):ℂ)) 0 1 := by
  have nr (b : ℝ) (p : 0<b) (k : ℕ) : (k:ℂ) ≠ -(b:ℂ) := by
    intro e
    have t := congrArg Complex.re e
    simp at t
    have := Nat.cast_nonneg (α:=ℝ) k
    linarith
  have r := ordinaryHypergeometricSeries_radius_eq_one ℂ (a:ℂ) (a:ℂ) ((2*a:ℝ):ℂ)
    (fun k ↦ ⟨nr a ha k,nr a ha k,nr _ (by positivity) k⟩)
  rw [← r]
  exact (ordinaryHypergeometricSeries ℂ (a:ℂ) (a:ℂ) ((2*a:ℝ):ℂ)).hasFPowerSeriesOnBall (r ▸ zero_lt_one)

theorem gauss_analytic_disk {a : ℝ} (ha : 0<a) : AnalyticOnNhd ℂ (complexGauss a) D := by
  simpa only [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one] using (gauss_ball ha).analyticOnNhd

private theorem poch_cast (a : ℝ) (n : ℕ) : (((ascPochhammer ℝ n).eval a:ℝ):ℂ) = (ascPochhammer ℂ n).eval (a:ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [ascPochhammer_succ_eval,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,ih]

theorem gauss_taylor {a : ℝ} (ha : 0<a) (n : ℕ) :
    (taylorAtZero (complexGauss a)).coeff n = (coefficient a n:ℂ) := by
  let p := (gauss_ball ha).hasFPowerSeriesAt
  have eqn := p.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries p
  have hc := congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ ↦ P.coeff n) eqn
  simpa [taylorAtZero,ordinaryHypergeometricSeries,coefficient,ordinaryHypergeometricCoefficient,poch_cast,div_eq_mul_inv,mul_comm] using hc

/-- The differential operator z d/dz + b. -/
def shift (b : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := id * deriv f + b • f

private theorem analytic_shift {S : Set ℂ} (b : ℂ) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f S) :
    AnalyticOnNhd ℂ (shift b f) S := fun z hz ↦
  (analyticAt_id.mul (hf z hz).deriv).add (analyticAt_const.mul (hf z hz))

private theorem coeff_deriv (f : ℂ → ℂ) (n : ℕ) :
    (taylorAtZero (deriv f)).coeff n = (n+1:ℂ)*(taylorAtZero f).coeff (n+1) := by
  simp only [taylorAtZero,coeff_mk,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

private theorem coeff_shift (b : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    (taylorAtZero (shift b f)).coeff n = (n+b)*(taylorAtZero f).coeff n := by
  have add' {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
      taylorAtZero (u+v) = taylorAtZero u+taylorAtZero v := by
    ext i; simp [taylorAtZero,iteratedDeriv_add hu.contDiffAt hv.contDiffAt,mul_add]
  have scalar : taylorAtZero (b • f) = b • taylorAtZero f := by
    ext i; simp [taylorAtZero,iteratedDeriv_const_smul_field,smul_eq_mul,mul_left_comm]
  rw [shift,add' (v:=b • f) (analyticAt_id.mul hf.deriv) (by exact analyticAt_const.mul hf),scalar,
    taylorAtZero_mul analyticAt_id hf.deriv,PadicDisc.taylor_id]
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_add,coeff_succ_X_mul,coeff_smul,smul_eq_mul,coeff_deriv,Nat.cast_succ]
    ring

private theorem from_taylor {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    (eqn : taylorAtZero f = taylorAtZero g) : Set.EqOn f g D := by
  intro z hz
  have has (u : ℂ → ℂ) (hu : AnalyticOnNhd ℂ u D) :
      HasSum (fun n ↦ (taylorAtZero u).coeff n*z^n) (u z) := by
    apply (Complex.hasSum_taylorSeries_on_ball hu.differentiableOn hz).congr_fun
    intro n; simp [taylorAtZero,smul_eq_mul]; ring
  exact (eqn ▸ has f hf).unique (has g hg)

theorem gauss_euler_equation {a : ℝ} (ha : 0<a) :
    Set.EqOn (shift 0 (shift ((2*a-1:ℝ):ℂ) (complexGauss a)))
      (id * shift (a:ℂ) (shift (a:ℂ) (complexGauss a))) D := by
  have A := gauss_analytic_disk ha
  have z0 : (0:ℂ)∈D := mem_ball_self one_pos
  apply from_taylor (analytic_shift _ (analytic_shift _ A)) (fun z hz ↦ analyticAt_id.mul ((analytic_shift _ (analytic_shift _ A)) z hz))
  ext n
  rw [coeff_shift _ (analytic_shift _ A 0 z0),coeff_shift _ (A 0 z0),taylorAtZero_mul analyticAt_id (analytic_shift _ (analytic_shift _ A) 0 z0),PadicDisc.taylor_id]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul,coeff_shift _ (analytic_shift _ A 0 z0),coeff_shift _ (A 0 z0),gauss_taylor ha,gauss_taylor ha]
    push_cast
    have eqn := congrArg Complex.ofReal (coefficient_step ha n)
    push_cast at eqn
    linear_combination eqn


private theorem shift_apply (b : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    shift b f z = z*deriv f z+b*f z := rfl

private theorem shift_deriv {z : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) (b : ℂ) :
    deriv (shift b f) z = z*deriv (deriv f) z+(1+b)*deriv f z := by
  have d := (((hasDerivAt_id z).mul hf.deriv.differentiableAt.hasDerivAt).add
    (hf.differentiableAt.hasDerivAt.const_mul b)).deriv
  change deriv ((id * deriv f)+(fun y ↦ b*f y)) z=_ at d
  change deriv ((id * deriv f)+(fun y ↦ b*f y)) z=_
  rw [d]
  simp
  ring

/-- The zero-balanced Gauss differential equation holds at every point of
the open disk, including the regular analytic branch at zero. -/
theorem gauss_ode {a : ℝ} (ha : 0<a) {z : ℂ} (hz : z∈D) :
    let f := complexGauss a
    z*(1-z)*deriv (deriv f) z+((2*a:ℂ)-(2*a+1)*z)*deriv f z-(a:ℂ)^2*f z = 0 := by
  let f := complexGauss a
  let lhs := fun z : ℂ ↦ z*(1-z)*deriv (deriv f) z+((2*a:ℂ)-(2*a+1)*z)*deriv f z-(a:ℂ)^2*f z
  change lhs z=0
  have all (w : ℂ) (hw : w∈D) (nw : w≠0) : lhs w=0 := by
    have an := gauss_analytic_disk ha w hw
    have e := gauss_euler_equation ha hw
    change shift 0 (shift _ f) w = w*shift (a:ℂ) (shift (a:ℂ) f) w at e
    simp only [shift_apply,shift_deriv (show AnalyticAt ℂ f w from an),Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one] at e
    apply mul_left_cancel₀ nw
    dsimp only [lhs]
    linear_combination e
  by_cases nz : z≠0
  · exact all z hz nz
  · push Not at nz
    subst z
    have f0 : AnalyticAt ℂ f 0 := gauss_analytic_disk ha 0 hz
    have an : AnalyticAt ℂ lhs 0 := by dsimp only [lhs]; fun_prop (disch := first | exact f0 | exact f0.deriv | exact f0.deriv.deriv)
    exact tendsto_nhds_unique_of_eventuallyEq (an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
      (by filter_upwards [self_mem_nhdsWithin (s:={(0:ℂ)}ᶜ),mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] with w nw hw; exact all w hw nw)

private theorem positive_parameters {N : ℕ} (h : 2≤N) : 0<upper N ∧ 0<lower N := by
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  exact ⟨by unfold upper; positivity,div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN)) (by norm_num)⟩

def invariant (N : ℕ) (s : ℂ) : ℂ :=
  let u := complexGauss (upper N)
  let v := complexGauss (lower N)
  (1-s)*(u s*v s+N*s*(deriv u s*v s-u s*deriv v s))

/-- The Wronskian of the two actual Gauss branches, normalized to one. -/
theorem invariant_eq {N : ℕ} (h : 2≤N) : Set.EqOn (invariant N) (fun _ ↦ 1) D := by
  let u := complexGauss (upper N)
  let v := complexGauss (lower N)
  have au : AnalyticOnNhd ℂ u D := gauss_analytic_disk (positive_parameters h).1
  have av : AnalyticOnNhd ℂ v D := gauss_analytic_disk (positive_parameters h).2
  have an : AnalyticOnNhd ℂ (invariant N) D := by
    intro s hs
    change AnalyticAt ℂ (fun s : ℂ ↦ (1-s)*(u s*v s+N*s*(deriv u s*v s-u s*deriv v s))) s
    exact (analyticAt_const.sub analyticAt_id).mul (((au s hs).mul (av s hs)).add
      ((analyticAt_const.mul analyticAt_id).mul (((au s hs).deriv.mul (av s hs)).sub ((au s hs).mul (av s hs).deriv))))
  apply isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) 1).isPreconnected an.differentiableOn (differentiableOn_const (1:ℂ)) _ (mem_ball_self one_pos)
  · simp [invariant,complexGauss]
  · intro s hs
    have U := (au s hs).differentiableAt.hasDerivAt
    have V := (av s hs).differentiableAt.hasDerivAt
    have U' := (au s hs).deriv.differentiableAt.hasDerivAt
    have V' := (av s hs).deriv.differentiableAt.hasDerivAt
    have der := (((hasDerivAt_const s (1:ℂ)).sub (hasDerivAt_id s)).mul ((U.mul V).add
      (((hasDerivAt_id s).const_mul (N:ℂ)).mul ((U'.mul V).sub (U.mul V'))))).deriv
    change deriv (invariant N) s = _ at der
    rw [der,deriv_const]
    have eu := gauss_ode (positive_parameters h).1 hs
    have ev := gauss_ode (positive_parameters h).2 hs
    change s*(1-s)*deriv (deriv u) s+(2*(upper N:ℂ)-(2*(upper N:ℂ)+1)*s)*deriv u s-(upper N:ℂ)^2*u s=0 at eu
    change s*(1-s)*deriv (deriv v) s+(2*(lower N:ℂ)-(2*(lower N:ℂ)+1)*s)*deriv v s-(lower N:ℂ)^2*v s=0 at ev
    have eu' := congrArg ((N:ℂ)*v s * ·) eu
    have ev' := congrArg ((N:ℂ)*u s * ·) ev
    simp only [upper,lower,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat] at eu' ev'
    have n : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,id_eq]
    linear_combination (norm := (field_simp [n]; ring)) eu' - ev'


theorem gauss_sum {a : ℝ} (ha : 0<a) {z : ℂ} (hz : z∈D) :
    HasSum (fun n : ℕ ↦ (coefficient a n:ℂ)*z^n) (complexGauss a z) := by
  have mem : z ∈ Metric.eball (0:ℂ) 1 := by simpa [← ENNReal.coe_one] using hz
  have s := (gauss_ball ha).hasSum mem
  rw [ordinaryHypergeometricSeries_apply_eq'] at s
  simpa [coefficient,ordinaryHypergeometricCoefficient,poch_cast] using s

private theorem coeff_decreases {a : ℝ} (ha : 0<a) (small : a≤1) (n : ℕ) :
    coefficient a (n+1) ≤ coefficient a n := by
  have mult : 0 < (n+1:ℝ)*(n+2*a) := by positivity
  apply le_of_mul_le_mul_left _ mult
  rw [coefficient_step ha]
  apply mul_le_mul_of_nonneg_right _ (coefficient_pos ha _).le
  have hn := Nat.cast_nonneg (α:=ℝ) n
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr small)]

/-- The Gauss denominator has no zeros anywhere in the unit disk. Its
monotone coefficients control the difference from a geometric series. -/
theorem zero_free_gauss {a : ℝ} (ha : 0<a) (small : a≤1) {z : ℂ} (hz : z∈D) :
    complexGauss a z ≠ 0 := by
  let c := coefficient a
  let b (n : ℕ) := c n-c (n+1)
  have c0 : c 0=1 := by simp [c,coefficient,ordinaryHypergeometricCoefficient]
  have b0 (n : ℕ) : 0≤b n := sub_nonneg.mpr (coeff_decreases ha small n)
  have mass (k : ℕ) : ∑ n ∈ Finset.range k, b n ≤ 1 := by
    rw [show (∑ n ∈ Finset.range k, b n)=c 0-c k from Finset.sum_range_sub' c k,c0]
    linarith [(coefficient_pos ha k : 0<c k)]
  have rz := mem_ball_zero_iff.mp hz
  have cap (k : ℕ) : ∑ n ∈ Finset.range k, ‖(b n:ℂ)*z^(n+1)‖ ≤ ‖z‖ := calc
    _ ≤ ∑ n ∈ Finset.range k, b n * ‖z‖ := by
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (b0 _),norm_pow,pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ (norm_nonneg _) rz.le)) (b0 n)
    _ = (∑ n ∈ Finset.range k,b n)*‖z‖ := by rw [Finset.sum_mul]
    _ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) (mass k)
  have s := gauss_sum ha hz
  change HasSum (fun n : ℕ ↦ (c n:ℂ)*z^n) (complexGauss a z) at s
  have t : HasSum (fun n : ℕ ↦ (c (n+1):ℂ)*z^(n+1)) (complexGauss a z-1) := by
    apply (hasSum_nat_add_iff 1 (f:=fun n : ℕ ↦ (c n:ℂ)*z^n)).mpr
    simpa [c0] using s
  have bsum : HasSum (fun n : ℕ ↦ (b n:ℂ)*z^(n+1)) (z*complexGauss a z-(complexGauss a z-1)) := by
    apply ((s.mul_left z).sub t).congr_fun
    intro n
    simp only [b,Complex.ofReal_sub,pow_succ]
    ring
  have nbound := (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) cap)).trans
    (Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) cap)
  rw [bsum.tsum_eq] at nbound
  intro zero
  simp [zero] at nbound
  linarith

private theorem lower_le_one (N : ℕ) : lower N≤1 := by
  unfold lower; have : 0 ≤ (N:ℝ)⁻¹ := by positivity
  linarith

/-- The normalized inverse Schwarz expression analytically continues
to the entire source coordinate disk and is locally univalent there. -/
theorem schwarz_deriv_disk {N : ℕ} (h : 2≤N) {z : ℂ} (hz : z∈D) :
    HasDerivAt (schwarz N)
      ((scale N:ℂ)⁻¹/((1-z^N)*complexGauss (lower N) (z^N)^2)) z := by
  have hn : N≠0 := by omega
  have pz : z^N∈D := mem_ball_zero_iff.mpr (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) hn)
  let s := z^N
  let u := complexGauss (upper N)
  let v := complexGauss (lower N)
  have a := (gauss_analytic_disk (positive_parameters h).1 s pz).differentiableAt.hasDerivAt.comp z (hasDerivAt_pow N z)
  have b := (gauss_analytic_disk (positive_parameters h).2 s pz).differentiableAt.hasDerivAt.comp z (hasDerivAt_pow N z)
  have nz : v s≠0 := zero_free_gauss (positive_parameters h).2 (lower_le_one N) pz
  have d := ((hasDerivAt_id z).const_mul (scale N:ℂ)⁻¹).mul (a.div b nz)
  apply d.congr_deriv
  have inv := invariant_eq h pz
  change (1-s)*(u s*v s+N*s*(deriv u s*v s-u s*deriv v s))=1 at inv
  have one : 1-s ≠ 0 := by intro e; simp [e] at inv
  let C : ℂ := (scale N:ℂ)⁻¹
  change C * 1*(u s/v s)+C*z*((deriv u s*((N:ℂ)*z^(N-1))*v s-u s*(deriv v s*((N:ℂ)*z^(N-1))))/v s^2) = C/((1-s)*v s^2)
  have powid : z*z^(N-1) = s := by rw [←pow_succ']; congr 1; omega
  field_simp [nz,one]
  linear_combination C*inv + C*(1-s)*N*(deriv u s*v s-u s*deriv v s)*powid

end OggCES.CDT.Schwarz
