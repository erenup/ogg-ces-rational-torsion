module

public import OggCES.CDTParameterBound

/-! A rank estimate obtained by letting the degree of the auxiliary
polynomial grow. The initial and final norms of the independent functions
disappear in the limit. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT

open Filter Topology

theorem slope_of_log_error {s t A B : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, s*(n:ℝ) ≤ t*n + A*Real.log n + B) : s ≤ t := by
  have loglim : Tendsto (fun n : ℕ ↦ Real.log n / (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have invlim : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ ↦ t + A*(Real.log n / (n:ℝ)) + B*(n:ℝ)⁻¹) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds.add (loglim.const_mul A)).add (invlim.const_mul B)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  -- Use positive indices when dividing the linear estimate.
  filter_upwards [h, eventually_gt_atTop 0] with n hn pos
  have np : 0 < (n:ℝ) := by exact_mod_cast pos
  rw [← div_le_div_iff_of_pos_right np] at hn
  convert hn using 1 <;> field_simp

/-- For an integral parameter and integral Taylor series, an expanding
change of coordinate bounds the cardinal of every independent family.
The free integer q trades the initial radius against the outer norm of p. -/
theorem holonomy_rank_bound {I K : Type*} [Fintype I] [Field K] [Algebra (RatFunc ℚ) K]
    (embed : PowerSeries ℤ →+* K) (p : PowerSeries ℤ)
    (parameter : embed p = algebraMap (RatFunc ℚ) K RatFunc.X) (f : I → PowerSeries ℤ)
    (indep : LinearIndependent (RatFunc ℚ) (fun i ↦ embed (f i))) {u : PowerSeries ℂ}
    {r B T L : ℝ} (a : TwoDiscs p u r 1 L) (v : ∀ i, TwoDiscs (f i) u r B T)
    (hr : 0 < r) (r1 : r ≤ 1) (hB : 1 ≤ B) (hT : 0 < T) (hL : 1 ≤ L)
    (expand : 1 ≤ ‖u.constantCoeff‖) (q : ℕ) (hq : 0 < q) :
    (Fintype.card I : ℝ) * (Real.log ‖u.constantCoeff‖ + Real.log r / q) ≤
      (q+1 : ℝ) * Real.log L := by
  let m := Fintype.card I
  change (m:ℝ) * _ ≤ _
  have Lpos : 0 < L := zero_lt_one.trans_le hL
  have Bpos : 0 < B := zero_lt_one.trans_le hB
  have bpos : 0 < ‖u.constantCoeff‖ := zero_lt_one.trans_le expand
  have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
  have logr : Real.log r ≤ 0 := Real.log_nonpos hr.le r1
  by_cases mz : m = 0
  · simp only [mz, Nat.cast_zero, zero_mul]
    positivity [Real.log_nonneg hL]
  have mpos : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero mz
  let c : ℝ := m * ((q:ℝ)+1)
  have cp : 0 < c := by dsimp [c]; positivity
  let A : ℝ := 1+1/(q:ℝ)
  let B' : ℝ := A*Real.log c + Real.log B/q + Real.log T
  apply slope_of_log_error (A := A) (B := B')
  filter_upwards [eventually_gt_atTop 0] with t tpos
  let D := (q+1)*t
  let n := m*t-1
  have nt : n+1 = m*t := Nat.sub_add_cancel (by dsimp [m] at *; exact Nat.mul_pos (Nat.pos_of_ne_zero mz) tpos)
  have more : n+1 < Fintype.card I * D := by
    rw [nt]
    change m*t < m*((q+1)*t)
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (Nat.pos_of_ne_zero mz)
  have tr : 0 < (t:ℝ) := by exact_mod_cast tpos
  have nreal : (n:ℝ)+1 = (m:ℝ)*t := by exact_mod_cast nt
  have card : ((Fintype.card I * D : ℕ):ℝ) = c*t := by simp [D, c, m, mul_assoc]
  have roots : (r^n) ≤ 1 := pow_le_one₀ hr.le r1
  have maxeq : max 1 (B / r^n) = B / r^n :=
    max_eq_right ((one_le_div (by positivity)).mpr (roots.trans hB))
  have ex : (((n+1:ℕ):ℝ) / (c*(t:ℝ) - ((n+1:ℕ):ℝ))) = 1/(q:ℝ) := by
    rw [nt]
    push_cast
    have eqn : c*(t:ℝ) - (m:ℝ)*t = ((m:ℝ)*t)*q := by dsimp [c]; ring
    rw [eqn]
    field_simp
  have h := parameter_bound embed p parameter f indep a v hr r1 Bpos.le hT.le hL expand D n more
  rw [card, maxeq, ex] at h
  have lp := Real.log_le_log (pow_pos bpos _) h
  have ctn : c*(t:ℝ) ≠ 0 := (mul_pos cp tr).ne'
  have fac : 0 < c*t*(B/r^n) := by positivity
  rw [Real.log_pow, Real.log_mul (mul_ne_zero ctn (Real.rpow_pos_of_pos fac _).ne') (by positivity),
    Real.log_mul ctn (Real.rpow_pos_of_pos fac _).ne', Real.log_rpow fac, Real.log_mul ctn (by positivity),
    Real.log_mul cp.ne' tr.ne', Real.log_div Bpos.ne' (pow_pos hr _).ne', Real.log_pow,
    Real.log_mul (pow_pos Lpos _).ne' hT.ne', Real.log_pow] at lp
  have rerr : (n:ℝ)*Real.log r ≥ ((m:ℝ)*t)*Real.log r :=
    mul_le_mul_of_nonpos_right (by linarith) logr
  dsimp [D] at lp
  push_cast at lp
  dsimp [A, B']
  field_simp [qpos.ne'] at lp ⊢
  rw [nreal] at lp
  nlinarith only [lp, rerr]

end OggCES.CDT

