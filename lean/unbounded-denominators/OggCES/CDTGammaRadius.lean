module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic

/-! A quantitative lower bound for the Gamma quotient in the conformal
radius formula of Calegari–Dimitrov–Tang, Theorem 5.1.4. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open Filter Finset Real
open scoped Topology

private def plusFactor (x : ℝ) (j : ℕ) := (1-x/2+j)^2*(1+x+j)
private def minusFactor (x : ℝ) (j : ℕ) := (1+x/2+j)^2*(1-x+j)

private theorem product_estimate {x : ℝ} (hx : 0 ≤ x) (small : x < 1) (n : ℕ) :
    (1+x^3/2) * (∏ j ∈ range (n+1), minusFactor x j) ≤ ∏ j ∈ range (n+1), plusFactor x j := by
  have step (j : ℕ) : minusFactor x j ≤ plusFactor x j := by
    have : plusFactor x j - minusFactor x j = x^3/2 := by unfold plusFactor minusFactor; ring
    have : 0 ≤ x^3 := by positivity
    linarith
  induction n with
  | zero =>
    simp only [zero_add,prod_range_one,plusFactor,minusFactor,Nat.cast_zero,add_zero]
    have diff : (1-x/2)^2*(1+x) - (1+x/2)^2*(1-x) = x^3/2 := by ring
    have le : (1+x/2)^2*(1-x) ≤ 1 := by nlinarith [sq_nonneg x,pow_nonneg hx 3]
    have pos : 0 ≤ x^3/2 := by positivity
    linarith [mul_le_mul_of_nonneg_left le pos]
  | succ n ih =>
    rw [prod_range_succ (minusFactor x) (n+1),prod_range_succ (plusFactor x) (n+1),← mul_assoc]
    apply mul_le_mul ih (step _)
    · apply mul_nonneg (sq_nonneg _)
      have h : 0 ≤ ((n+1:ℕ):ℝ) := by positivity
      linarith
    · exact Finset.prod_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (by positivity)

private theorem gammaSeq_estimate {x : ℝ} (hx : 0 ≤ x) (small : x < 1) {n : ℕ} (hn : 0 < n) :
    (1+x^3/2)*(GammaSeq (1-x/2) n)^2*GammaSeq (1+x) n ≤
      (GammaSeq (1+x/2) n)^2*GammaSeq (1-x) n := by
  let S := range (n+1)
  let P (s : ℝ) := ∏ j ∈ S, (s+j)
  let A (s : ℝ) := (n:ℝ)^s*(n.factorial:ℝ)
  have ga (s : ℝ) : GammaSeq s n = A s / P s := rfl
  have ppos (s : ℝ) (hs : 0 < s) : 0 < P s := Finset.prod_pos fun j _ ↦ by positivity
  have num (s t : ℝ) (eqn : s+s+t = 3) : A s ^ 2 * A t = (n:ℝ)^(3:ℝ)*(n.factorial:ℝ)^3 := by
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp [A]
    rw [← eqn,Real.rpow_add pos,Real.rpow_add pos]; ring
  have prod (s t : ℝ) : P s^2 * P t = ∏ j ∈ S, ((s+j)^2*(t+j)) := by
    rw [Finset.prod_mul_distrib,← Finset.prod_pow]
  have p1 := ppos (1-x/2) (by linarith)
  have p2 := ppos (1+x) (by linarith)
  have p3 := ppos (1+x/2) (by linarith)
  have p4 := ppos (1-x) (by linarith)
  simp only [ga,div_pow]
  rw [mul_assoc (1+x^3/2),div_mul_div_comm,div_mul_div_comm,
    num _ _ (by ring),num _ _ (by ring),mul_div_assoc',div_le_div_iff₀ (mul_pos (sq_pos_of_pos p1) p2) (mul_pos (sq_pos_of_pos p3) p4)]
  rw [prod,prod]
  have le := product_estimate hx small n
  change (1+x^3/2)*_ * (∏ j ∈ S, minusFactor x j) ≤ _ * (∏ j ∈ S, plusFactor x j)
  calc
    _ = ((n:ℝ)^(3:ℝ)*(n.factorial:ℝ)^3)*((1+x^3/2)*∏ j ∈ S, minusFactor x j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left le (by positivity)

/-- For 0 ≤ x < 1 the normalized Gamma factor exceeds 1 by at least x³/2. -/
theorem gamma_ratio_lower {x : ℝ} (hx : 0 ≤ x) (small : x < 1) :
    1+x^3/2 ≤ (Gamma (1+x/2))^2 * Gamma (1-x) / ((Gamma (1-x/2))^2 * Gamma (1+x)) := by
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos (Gamma_pos_of_pos (by linarith))) (Gamma_pos_of_pos (by linarith)))).mpr
  rw [← mul_assoc]
  apply le_of_tendsto_of_tendsto'
    (((tendsto_const_nhds (x := 1+x^3/2)).mul ((GammaSeq_tendsto_Gamma _).pow 2)).mul (GammaSeq_tendsto_Gamma _))
    (((GammaSeq_tendsto_Gamma _).pow 2).mul (GammaSeq_tendsto_Gamma _))
  intro n
  by_cases h : 0 < n
  · exact gammaSeq_estimate hx small h
  · have e : n = 0 := by omega
    subst n
    simp [GammaSeq,Real.zero_rpow (by linarith : 1-x/2 ≠ 0),Real.zero_rpow (by linarith : 1+x/2 ≠ 0)]

/-- The normalized conformal factor in the explicit radius formula. -/
def normalizedGammaFactor (N : ℕ) : ℝ :=
  let x := (N:ℝ)⁻¹
  Gamma (1+x/2)^2 * Gamma (1-x) / (Gamma (1-x/2)^2 * Gamma (1+x))

/-- Quantitative expansion survives shrinking the parameter disk by order N⁻³. -/
theorem gamma_factor_after_shrinking {N : ℕ} (h : 2 ≤ N) :
    1 + ((N:ℝ)⁻¹)^3 / 8 ≤ (1 - ((N:ℝ)⁻¹)^3 / 4) * normalizedGammaFactor N := by
  let x := (N:ℝ)⁻¹
  have pos : 0 < x := by dsimp [x]; positivity
  have small : x < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < N by omega))
  have d : 0 ≤ x^3 := by positivity
  have cap : x^3 ≤ 1 := pow_le_one₀ pos.le small.le
  have fac : 1+x^3/2 ≤ normalizedGammaFactor N := gamma_ratio_lower pos.le small
  change 1+x^3/8 ≤ (1-x^3/4)*_
  calc
    _ ≤ (1-x^3/4)*(1+x^3/2) := by nlinarith [mul_nonneg d (sub_nonneg.mpr cap)]
    _ ≤ _ := mul_le_mul_of_nonneg_left fac (by linarith)

/-- A lower logarithmic bound with a fixed constant at every level N ≥ 2. -/
theorem log_gamma_factor_lower {N : ℕ} (h : 2 ≤ N) :
    ((N:ℝ)⁻¹)^3 / 3 ≤ Real.log (normalizedGammaFactor N) := by
  let x := (N:ℝ)⁻¹
  have pos : 0 < x := by dsimp [x]; positivity
  have small : x < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < N by omega))
  have d : 0 ≤ x^3 := by positivity
  have cap : x^3 ≤ 1 := pow_le_one₀ pos.le small.le
  have fac : 1+x^3/2 ≤ normalizedGammaFactor N := gamma_ratio_lower pos.le small
  calc
    x^3/3 ≤ 2*(x^3/2)/(x^3/2+2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg d (sub_nonneg.mpr cap)]
    _ ≤ Real.log (1+x^3/2) := Real.le_log_one_add_of_nonneg (by positivity)
    _ ≤ _ := Real.log_le_log (by positivity) fac

end OggCES.CDT

