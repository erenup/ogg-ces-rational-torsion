module
public import OggCES.CDTHolonomyBound
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A multivariate auxiliary-function rank estimate linear in the inverse
logarithmic expansion factor. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open Filter Metric J0

theorem auxiliary_row_bound (t d : ℕ) (ht : 0 < t) :
    (d+d*t).choose (d*t) ≤ (6*t)^d := by
  rw [← Nat.choose_symm_add (a := d) (b := d*t)]
  have h := Nat.choose_le_pow_div (α := ℝ) d (d+d*t)
  have expb : Real.exp (d:ℝ) ≤ (3:ℝ)^d := by
    calc
      Real.exp (d:ℝ) = Real.exp 1 ^ d := by rw [← Real.exp_natCast_mul,mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have fac := (Real.pow_div_factorial_le_exp (x := (d:ℝ)) (by positivity) d).trans expb
  have bound : ((d+d*t).choose d : ℝ) ≤ (6*(t:ℝ))^d := calc
    _ ≤ _ := h
    _ = ((d:ℝ)^d / d.factorial) * (1+t)^d := by push_cast; rw [← mul_div_right_comm, ← mul_pow]; ring_nf
    _ ≤ (3:ℝ)^d * (1+t)^d := mul_le_mul_of_nonneg_right fac (by positivity)
    _ ≤ (6*(t:ℝ))^d := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
      linarith
  exact_mod_cast bound

theorem tensor_parameter_bound {I K : Type*} [Fintype I] [Field K] [Algebra (RatFunc ℚ) K]
    (embed : PowerSeries ℤ →+* K) (p : PowerSeries ℤ)
    (parameter : embed p = algebraMap (RatFunc ℚ) K RatFunc.X) (f : I → PowerSeries ℤ)
    (indep : LinearIndependent (RatFunc ℚ) (fun i ↦ embed (f i))) {u : PowerSeries ℂ}
    {r B T L : ℝ} (a : TwoDiscs p u r 1 L) (v : ∀ i, TwoDiscs (f i) u r B T)
    (hr : 0 < r) (r1 : r ≤ 1) (hB : 0 ≤ B) (hT : 0 ≤ T) (hL : 1 ≤ L)
    (expand : 1 ≤ ‖u.constantCoeff‖) (D d n : ℕ)
    (more : (d+n).choose n < (Fintype.card I * D)^d) :
    ‖u.constantCoeff‖^(n+1) ≤ (((Fintype.card I * D)^d : ℕ) : ℝ) *
      (((((Fintype.card I * D)^d : ℕ) : ℝ) * max 1 (B^d/r^n)) ^
        (((d+n).choose n : ℝ) / (((Fintype.card I * D)^d : ℕ) - ((d+n).choose n : ℝ)))) *
        (L^D*T)^d := by
  let V (j : I × Fin D) := powerColumn a (v j.1) hr hL hT j.2
  have e := auxiliary_inequality _ (independent_parameter_columns embed p parameter f indep D)
    (fun j ↦ (V j).inner) (fun j ↦ (V j).outer) u 1 (by simp) (fun j ↦ (V j).inner_series)
    (fun j ↦ by simpa using (V j).outer_series) hr r1 hB (by positivity : 0 ≤ L^D*T) expand
    (fun j ↦ (V j).inner_regular) (fun j ↦ (V j).inner_norm)
    (fun j ↦ (V j).outer_regular) (fun j ↦ (V j).outer_norm) d n (by simpa using more)
  simpa using e

private theorem rank_of_tensor_bounds (m : ℕ) {β r B T L : ℝ} (expand : 1 ≤ β)
    (hr : 0 < r) (r1 : r ≤ 1) (hB : 1 ≤ B) (hT : 0 < T) (hL : 1 ≤ L)
    (amplify : ∀ D d n : ℕ, (d+n).choose n < (m*D)^d →
      β^(n+1) ≤ (((m*D)^d : ℕ) : ℝ) * (((((m*D)^d : ℕ) : ℝ) * max 1 (B^d/r^n)) ^
        (((d+n).choose n : ℝ) / (((m*D)^d : ℕ) - ((d+n).choose n : ℝ)))) * (L^D*T)^d) :
    (m:ℝ)*Real.log β ≤ 12*Real.log L := by
  by_cases mz : m = 0
  · rw [mz, Nat.cast_zero,zero_mul]
    positivity [Real.log_nonneg hL]
  have mp : 0 < m := Nat.pos_of_ne_zero mz
  have bp : 0 < β := zero_lt_one.trans_le expand
  have lb : 0 ≤ Real.log β := Real.log_nonneg expand
  have Bp : 0 < B := zero_lt_one.trans_le hB
  have Lp : 0 < L := zero_lt_one.trans_le hL
  let A := (12:ℝ)*m
  have Ap : 0 < A := by dsimp [A]; positivity
  apply slope_of_log_error (A := 2) (B := 2*Real.log A + Real.log B - m*Real.log r + Real.log T)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
  have tp : 0 < t := ht
  have tr : (0:ℝ) < t := by exact_mod_cast tp
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  let D := 12*t
  let C := m*D
  let n := t*(m*t)
  let s := (t+n).choose n
  let P := C^t
  have cp : 0 < C := by dsimp [C,D]; positivity
  have sp : 0 < s := Nat.choose_pos (Nat.le_add_left _ _)
  have card : (t+1)*s ≤ P := calc
    _ ≤ 2^t * (6*(m*t))^t := Nat.mul_le_mul (show t+1 ≤ 2^t from Nat.lt_two_pow_self) (auxiliary_row_bound _ _ (Nat.mul_pos mp tp))
    _ = _ := by rw [← mul_pow]; dsimp [P,C,D]; congr 1; ring
  have more : s < P := by nlinarith only [card, Nat.mul_pos tp sp]
  have pr : (0:ℝ) < P := by exact_mod_cast (Nat.zero_lt_of_lt more)
  have ls : (s:ℝ) < P := by exact_mod_cast more
  have ratio : (s:ℝ)/((P:ℝ)-s) ≤ 1/(t:ℝ) := by
    apply (div_le_div_iff₀ (sub_pos.mpr ls) tr).mpr
    have bnd : ((t:ℝ)+1)*s ≤ P := by exact_mod_cast card
    linarith
  have raw := amplify D t n more
  change β^(n+1) ≤ (P:ℝ) * (((P:ℝ) * max 1 (B^t/r^n)) ^ ((s:ℝ)/((P:ℝ)-s))) * (L^D*T)^t at raw
  have maxeq : max 1 (B^t/r^n) = B^t/r^n := max_eq_right
    ((one_le_div (pow_pos hr n)).mpr ((pow_le_one₀ hr.le r1).trans (one_le_pow₀ hB)))
  rw [maxeq] at raw
  have arg : 0 < (P:ℝ) * (B^t/r^n) := by positivity
  have arg1 : 1 ≤ (P:ℝ) * (B^t/r^n) := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ P from Nat.zero_lt_of_lt more)) ((max_eq_right_iff).mp maxeq)
  have corr := mul_le_mul_of_nonneg_right ratio (Real.log_nonneg arg1)
  have est := Real.log_le_log (pow_pos bp (n+1)) raw
  rw [Real.log_pow, Real.log_mul (mul_pos pr (Real.rpow_pos_of_pos arg _)).ne' (by positivity),
    Real.log_mul pr.ne' (Real.rpow_pos_of_pos arg _).ne', Real.log_rpow arg] at est
  have simpArg : Real.log ((P:ℝ)*(B^t/r^n)) =
      (t:ℝ)*Real.log C + t*Real.log B - n*Real.log r := by
    rw [Real.log_mul pr.ne' (by positivity),Real.log_div (pow_pos Bp _).ne' (pow_pos hr _).ne',
      Real.log_pow,Real.log_pow,show (P:ℝ) = (C:ℝ)^t by simp [P], Real.log_pow]
    ring
  rw [simpArg] at corr est
  have nn : (n:ℝ) = t*(m*t) := by dsimp [n]; push_cast; rfl
  have dD : (D:ℝ) = 12*t := by simp [D]
  have mult : 1/(t:ℝ) * ((t:ℝ)*Real.log C+t*Real.log B-n*Real.log r) =
      Real.log C + Real.log B - (m*t)*Real.log r := by rw [nn]; field_simp
  rw [mult] at corr
  rw [show (P:ℝ) = (C:ℝ)^t by simp [P],Real.log_pow,Real.log_pow,
    Real.log_mul (pow_pos Lp _).ne' hT.ne',Real.log_pow] at est
  push_cast at est
  have c1 : (1:ℝ) ≤ C := by exact_mod_cast cp
  have bx := mul_le_mul_of_nonneg_right t1 (Real.log_nonneg hB)
  have cx := mul_le_mul_of_nonneg_right t1 (Real.log_nonneg c1)
  have main : (m:ℝ)*Real.log β*t ≤ (12*Real.log L)*t +
      2*Real.log C + Real.log B - m*Real.log r + Real.log T := by
    apply le_of_mul_le_mul_left (a:= (t:ℝ)) _ tr
    rw [nn,dD] at est
    rw [nn,show (P:ℝ) = (C:ℝ)^t by simp [P]] at corr
    nlinarith only [est,corr,bx,cx,lb]
  have C_eq : (C:ℝ) = A*t := by dsimp [C,A,D]; push_cast; ring
  rw [C_eq, Real.log_mul Ap.ne' tr.ne'] at main
  change (m:ℝ)*Real.log β*t ≤ _
  linarith

/-- The tensor estimate removes the initial radius from the final rank bound.
The rank grows at most linearly in the logarithmic size of the outer parameter. -/
theorem tensor_rank_bound {I K : Type*} [Fintype I] [Field K] [Algebra (RatFunc ℚ) K]
    (embed : PowerSeries ℤ →+* K) (p : PowerSeries ℤ)
    (parameter : embed p = algebraMap (RatFunc ℚ) K RatFunc.X) (f : I → PowerSeries ℤ)
    (indep : LinearIndependent (RatFunc ℚ) (fun i ↦ embed (f i))) {u : PowerSeries ℂ}
    {r B T L : ℝ} (a : TwoDiscs p u r 1 L) (v : ∀ i, TwoDiscs (f i) u r B T)
    (hr : 0 < r) (r1 : r ≤ 1) (hB : 1 ≤ B) (hT : 0 < T) (hL : 1 ≤ L)
    (expand : 1 ≤ ‖u.constantCoeff‖) :
    Fintype.card I * Real.log ‖u.constantCoeff‖ ≤ 12 * Real.log L := by
  exact rank_of_tensor_bounds _ expand hr r1 hB hT hL
    (tensor_parameter_bound embed p parameter f indep a v hr r1
      (zero_le_one.trans hB) hT.le hL expand)

/-- A common analytic multiplier controls the parameter by its weighted boundary
size. Both H and H·p are bounded by L, while H(0)=1 preserves the leading term. -/
theorem weighted_tensor_rank_bound {I K : Type*} [Fintype I] [Field K] [Algebra (RatFunc ℚ) K]
    (embed : PowerSeries ℤ →+* K) (p : PowerSeries ℤ)
    (parameter : embed p = algebraMap (RatFunc ℚ) K RatFunc.X) (f : I → PowerSeries ℤ)
    (indep : LinearIndependent (RatFunc ℚ) (fun i ↦ embed (f i))) {u : PowerSeries ℂ}
    {r B T Q L : ℝ} (a : TwoDiscs p u r 1 Q) (v : ∀ i, TwoDiscs (f i) u r B T)
    (hr : 0 < r) (r1 : r ≤ 1) (hB : 1 ≤ B) (hT : 0 < T) (hQ : 1 ≤ Q) (hL : 1 ≤ L)
    (expand : 1 ≤ ‖u.constantCoeff‖) (H : ℂ → ℂ) (reg : DiffContOnCl ℂ H (ball 0 1))
    (one : H 0 = 1) (weight : ∀ z ∈ sphere 0 1, ‖H z‖ ≤ L ∧ ‖H z*a.outer z‖ ≤ L) :
    Fintype.card I * Real.log ‖u.constantCoeff‖ ≤ 12 * Real.log L := by
  apply rank_of_tensor_bounds _ expand hr r1 hB hT hL
  intro D d n more
  let V (j : I × Fin D) := powerColumn a (v j.1) hr hQ hT.le j.2
  let G (j : I × Fin D) := (V j).outer * H^D
  have h₀ : PowerSeries.constantCoeff (taylorAtZero (H^D)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [taylorAtZero, one]
  have hD : DiffContOnCl ℂ (H^D) (ball 0 1) :=
    ⟨reg.differentiableOn.pow _,reg.continuousOn.pow _⟩
  have out (j : I × Fin D) : DiffContOnCl ℂ (G j) (ball 0 1) :=
    ⟨(V j).outer_regular.differentiableOn.mul hD.differentiableOn,
      (V j).outer_regular.continuousOn.mul hD.continuousOn⟩
  have size (j : I × Fin D) (z : ℂ) (hz : z ∈ sphere 0 1) : ‖G j z‖ ≤ L^D*T := by
    let k := j.2.val
    have kk : D-k+k = D := Nat.sub_add_cancel j.2.isLt.le
    have eqn : G j z = H z^(D-k) * (H z*a.outer z)^k * (v j.1).outer z := by
      change a.outer z^k * (v j.1).outer z * H z^D = _
      have hp : H z^D = H z^(D-k)*H z^k := (congrArg (H z ^ ·) kk.symm).trans (pow_add ..)
      rw [hp,mul_pow]
      ring
    rw [eqn,norm_mul,norm_mul,norm_pow,norm_pow]
    have prod := mul_le_mul_of_nonneg (pow_le_pow_left₀ (norm_nonneg _) (weight z hz).1 (D-k))
      (pow_le_pow_left₀ (norm_nonneg _) (weight z hz).2 k) (by positivity) (by positivity)
    rw [← pow_add,kk] at prod
    exact mul_le_mul_of_nonneg prod ((v j.1).outer_norm z hz) (by positivity) (by positivity)
  have e := auxiliary_inequality _ (independent_parameter_columns embed p parameter f indep D)
    (fun j ↦ (V j).inner) G u (taylorAtZero (H^D)) h₀ (fun j ↦ (V j).inner_series)
    (fun j ↦ by
      rw [(V j).outer_series]
      exact (taylorAtZero_mul ((V j).outer_regular.differentiableOn.analyticAt (ball_mem_nhds _ one_pos))
        (hD.differentiableOn.analyticAt (ball_mem_nhds _ one_pos))).symm)
    hr r1 (zero_le_one.trans hB) (by positivity : 0 ≤ L^D*T) expand
    (fun j ↦ (V j).inner_regular) (fun j ↦ (V j).inner_norm) out size d n (by simpa using more)
  simpa using e

end OggCES.CDT
