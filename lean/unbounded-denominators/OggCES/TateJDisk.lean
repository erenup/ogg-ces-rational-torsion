module

public import OggCES.JFourierBridge
public import Mathlib.Analysis.Normed.Ring.Ultra

/-! # The Tate j-series on the nonarchimedean punctured open unit disk -/

@[expose] public section
noncomputable section

namespace OggCES.J0.TateJ

open PowerSeries

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Evaluation of a series with integer coefficients in a normed field. -/
def value (A : PowerSeries ℤ) (q : K) : K := ∑' n : ℕ, (A.coeff n : K)*q^n

private theorem summable_value (A : PowerSeries ℤ) {q : K} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (A.coeff n : K)*q^n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq)
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_intCast_le_one K _)

omit [CompleteSpace K] in
private theorem pow_sub_norm {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans ih
    · rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)

/-- An integral series evaluated at two points of the open unit disk is 1-Lipschitz. -/
theorem norm_sub_value_le (A : PowerSeries ℤ) {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖value A x - value A y‖ ≤ ‖x-y‖ := by
  rw [value,value,← (summable_value A hx).tsum_sub (summable_value A hy)]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _)).trans (pow_sub_norm hx.le hy.le n)

omit [CompleteSpace K] [IsUltrametricDist K] in
@[simp] theorem value_zero (A : PowerSeries ℤ) : value A (0:K) = ((constantCoeff A : ℤ) : K) := by
  rw [value,tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
  simp

/-- p-adic evaluation of the same integral Laurent series as the complex j-invariant. -/
def j (q : K) : K := value JFourier.unitSeries q / q

theorem norm_unitSeries {q : K} (hq : ‖q‖ < 1) : ‖value JFourier.unitSeries q‖ = 1 := by
  have h := norm_sub_value_le JFourier.unitSeries hq (by simp : ‖(0:K)‖ < 1)
  simp only [value_zero,JFourier.unitSeries_constant,Int.cast_one,sub_zero] at h
  have ht : ‖value JFourier.unitSeries q - 1‖ < ‖(1:K)‖ := by simpa using h.trans_lt hq
  have sum := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ht.ne
  rw [max_eq_right ht.le] at sum
  simpa using sum

/-- Exact norm of the j-invariant on the punctured open unit disk. -/
theorem norm_j {q : K} (hq : ‖q‖ < 1) : ‖j q‖ = ‖q‖⁻¹ := by
  simp [j,norm_div,norm_unitSeries hq,one_div]

/-- The j-coordinate preserves the distances of the inverse parameters on the
punctured disk. In particular different Tate parameters give different values. -/
theorem norm_j_sub {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖j x - j y‖ = ‖x-y‖ / (‖x‖*‖y‖) := by
  by_cases same : x=y
  · simp [same]
  let U := value (K := K) JFourier.unitSeries
  have pos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr same)
  have small : ‖(U x - U y)*y‖ < ‖(y-x)*U y‖ := by
    rw [norm_mul,norm_mul,norm_unitSeries hy,mul_one,norm_sub_rev y x]
    exact (mul_le_mul_of_nonneg_right (norm_sub_value_le JFourier.unitSeries hx hy) (norm_nonneg y)).trans_lt
      (mul_lt_of_lt_one_right pos hy)
  have num : ‖U x*y-U y*x‖ = ‖x-y‖ := by
    rw [show U x*y-U y*x = (U x-U y)*y + (y-x)*U y by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm small.ne,max_eq_right small.le,
      norm_mul,norm_unitSeries hy,mul_one,norm_sub_rev]
  change ‖U x / x - U y / y‖ = _
  rw [div_sub_div _ _ hx0 hy0,norm_div,mul_comm x (U y),num,norm_mul]

theorem injOn_j : Set.InjOn (j (K := K)) {q | q ≠ 0 ∧ ‖q‖ < 1} := by
  intro x hx y hy h
  by_contra hxy
  have s := norm_j_sub hx.1 hy.1 hx.2 hy.2
  rw [h,sub_self,norm_zero] at s
  exact (ne_of_gt (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    (mul_pos (norm_pos_iff.mpr hx.1) (norm_pos_iff.mpr hy.1)))) s.symm

section Derivative

variable {L : Type*} [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]

theorem analyticAt_value (A : PowerSeries ℤ) {q : L} (hq : ‖q‖ < 1) : AnalyticAt L (value A) q := by
  let S := FormalMultilinearSeries.ofScalars L (fun n ↦ (A.coeff n : L))
  have P : HasFPowerSeriesOnBall (value A) S 0 1 := by
    constructor
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      lift r to NNReal using hr.ne_top
      apply FormalMultilinearSeries.le_radius_of_summable
      apply Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (by positivity))
        (fun n ↦ ?_) (summable_geometric_of_lt_one r.coe_nonneg (by simpa using hr))
      rw [FormalMultilinearSeries.ofScalars_norm]
      exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_intCast_le_one L _)
    · simp
    · intro y hy
      rw [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff] at hy
      simpa [S,value,mul_comm] using (summable_value A hy).hasSum
  apply P.analyticAt_of_mem
  rwa [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff]

/-- The derivative is nonzero everywhere on the punctured disk, with exact
norm. Here the norm is nontrivial, as is the case for the completed p-adic
algebraic closure. -/
theorem norm_deriv_j {q : L} (hn : q ≠ 0) (hq : ‖q‖ < 1) :
    ‖deriv (j (K := L)) q‖ = (‖q‖ * ‖q‖)⁻¹ := by
  have a : AnalyticAt L (j (K := L)) q := (analyticAt_value JFourier.unitSeries hq).div analyticAt_id hn
  have hl := a.differentiableAt.hasDerivAt.tendsto_slope.norm
  have lim : Filter.Tendsto (fun y : L ↦ (‖y‖ * ‖q‖)⁻¹) (nhds q) (nhds ((‖q‖ * ‖q‖)⁻¹)) :=
    ((continuous_norm.continuousAt.mul continuousAt_const).inv₀ (mul_ne_zero (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hn))).tendsto
  refine tendsto_nhds_unique hl ((lim.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hn),
    mem_nhdsWithin_of_mem_nhds (isOpen_lt continuous_norm continuous_const |>.mem_nhds hq)] with y hne hy0 hy
  have yq : y ≠ q := hne
  rw [slope_def_field,norm_div,norm_j_sub hy0 hn hy hq]
  have ny : ‖y-q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr yq)
  field_simp

theorem deriv_j_ne_zero {q : L} (hn : q ≠ 0) (hq : ‖q‖ < 1) : deriv (j (K := L)) q ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_deriv_j hn hq]
  exact inv_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hn))

/-- Pullback in the j-coordinate preserves the order of every meromorphic
germ at a nonzero parameter of norm less than one. -/
theorem order_comp_j [CharZero L] (F : L → L) {q : L} (hn : q ≠ 0) (hq : ‖q‖ < 1) :
    meromorphicOrderAt (F ∘ j) q = meromorphicOrderAt F (j q) :=
  meromorphicOrderAt_comp_of_deriv_ne_zero ((analyticAt_value JFourier.unitSeries hq).div analyticAt_id hn)
    (deriv_j_ne_zero hn hq)

end Derivative

end OggCES.J0.TateJ
