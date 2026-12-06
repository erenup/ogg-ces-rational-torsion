module
public import OggCES.CDTProximity

/-! Removing the dependence on larger radii from a logarithmic-derivative
estimate by iteration on a sequence of concentric circles. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open Filter Real Metric

/-- The outer circle means need only be locally bounded. No growth bound
at the boundary of the unit disk is needed in this iteration. -/
theorem bootstrap_circle_growth (V : ℝ → ℝ) (A B : ℝ) (b : 0 ≤ B)
    (localBound : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ M : ℝ, ∀ s, 0 ≤ s → s ≤ t → V s ≤ M)
    (step : ∀ r R : ℝ, 0 ≤ r → r < R → R < 1 →
      V r ≤ V R / 2 + A + B * Real.log ((R-r)⁻¹))
    {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) :
    V r ≤ 2 * (A + B*Real.log (4/(1-r)) + B*Real.log 2) := by
  let t := (1+r)/2
  let d := (1-r)/2
  have dp : 0 < d := by dsimp [d]; linarith
  let s := fun n : ℕ ↦ t-d/(2:ℝ)^n
  have s0 : s 0 = r := by simp [s,t,d]; ring
  have sdiff (n : ℕ) : s (n+1) - s n = d/(2*2^n) := by
    simp only [s,pow_succ]
    field_simp
    ring
  have inc (n : ℕ) : s n < s (n+1) := sub_pos.mp (sdiff n ▸ by positivity)
  have nn (n : ℕ) : 0 ≤ s n := by
    induction n with
    | zero => rwa [s0]
    | succ n ih => exact ih.trans (inc n).le
  have up (n : ℕ) : s n ≤ t := by dsimp [s]; linarith [div_nonneg dp.le (show 0 ≤ (2:ℝ)^n by positivity)]
  have t1 : t < 1 := by dsimp [t]; linarith
  obtain ⟨M,hm⟩ := localBound t ((nn 0).trans (up 0)) t1
  let C := A+B*Real.log (4/(1-r))
  let D := B*Real.log 2
  have d0 : 0 ≤ D := mul_nonneg b (Real.log_nonneg (by norm_num))
  let W := fun n : ℕ ↦ V (s n)-2*C-2*D*(n+1)
  have grow (n : ℕ) : 2*W n ≤ W (n+1) := by
    have h := step _ _ (nn n) (inc n) ((up _).trans_lt t1)
    have iden : (s (n+1)-s n)⁻¹ = 4/(1-r)*2^n := by
      rw [sdiff]
      dsimp [d]
      field_simp [show 1-r ≠ 0 from sub_ne_zero.mpr r1.ne']
      ring
    rw [iden,Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
    dsimp [C,D,W]
    push_cast
    linarith
  by_contra! bad
  have w0 : 0 < W 0 := by simp [W,s0,C,D]; linarith
  have lin (n : ℕ) : (n+1:ℝ)*W 0 ≤ W n := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      have g := grow n
      nlinarith [mul_nonneg (Nat.cast_nonneg n) w0.le]
  obtain ⟨k,hk⟩ := exists_nat_gt ((M-2*C)/W 0)
  have kbig := (div_lt_iff₀ w0).mp hk
  have l := lin k
  have u := hm _ (nn k) (up k)
  change _ ≤ V (s k)-2*C-2*D*(k+1) at l
  nlinarith [mul_nonneg d0 (show 0 ≤ (k:ℝ)+1 by positivity)]

end OggCES.CDT

