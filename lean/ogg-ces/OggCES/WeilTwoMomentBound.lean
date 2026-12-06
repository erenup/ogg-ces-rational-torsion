import OggCES.WeilTwoLogarithm

/-! # An upper bound for the class number using four Frobenius point counts over 𝔽₂ -/

noncomputable section
namespace OggCES.WeilTwo
open Real

/-- Real part of the n-th power sum of the Frobenius roots. -/
def tracePower (s : Multiset ℂ) (n : ℕ) : ℝ := ((s.map (fun z => z^n)).sum).re

theorem trace_cons (z : ℂ) (s : Multiset ℂ) (n : ℕ) :
    tracePower (z ::ₘ s) n = (z^n).re + tracePower s n := by
  simp [tracePower]

private def total (s : Multiset ℂ) : ℝ :=
  (s.card : ℝ)*(659/1000) + (79/1000)*(tracePower s 2-tracePower s 1) +
    (37/1000)*(tracePower s 3-tracePower s 1) + (9/1000)*(tracePower s 4-tracePower s 2)

/-- An upper bound for the sum of logarithms gives an upper bound for the
absolute value of the product, also when a factor vanishes. -/
theorem norm_prod_le_exp_sum (s : Multiset ℂ) (weight : ℂ → ℝ)
    (one : ∀ z ∈ s, log ‖1-z‖ ≤ weight z) :
    ‖(s.map (fun z => 1-z)).prod‖ ≤ exp (s.map weight).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have h := (le_exp_log _).trans (exp_le_exp.mpr (one z (Multiset.mem_cons_self _ _)))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul, Real.exp_add]
    exact mul_le_mul h (ih (fun x hx => one x (Multiset.mem_cons_of_mem hx))) (norm_nonneg _) (exp_pos _).le

private theorem prod_bound (s : Multiset ℂ) (norm : ∀ z ∈ s, ‖z‖ = sqrt 2) :
    ‖(s.map (fun z => 1-z)).prod‖ ≤ exp (total s) := by
  let w (z : ℂ) := 659/1000 + (79/1000)*((z^2).re-z.re) + (37/1000)*((z^3).re-z.re) +
    (9/1000)*((z^4).re-(z^2).re)
  have sum (t : Multiset ℂ) : (t.map w).sum = total t := by
    induction t using Multiset.induction_on with
    | empty => simp [total, tracePower]
    | cons z t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, total, w, trace_cons, pow_one,
        Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      ring
  rw [← sum]
  exact norm_prod_le_exp_sum s w (fun z hz => log_one_sub_le z (norm z hz))

/-- The bounds N₁ ≤ N₂, N₁ ≤ N₃ and N₂ ≤ N₄ on rational point counts yield
an explicit upper bound for the fixed Picard group. Here the roots are counted
with multiplicity, so their number is twice the genus. -/
theorem four_moment_bound (s : Multiset ℂ) (g : ℕ) (card : s.card = 2*g)
    (norm : ∀ z ∈ s, ‖z‖ = sqrt 2)
    (two : tracePower s 2-tracePower s 1 ≤ 2)
    (three : tracePower s 3-tracePower s 1 ≤ 6)
    (four : tracePower s 4-tracePower s 2 ≤ 12) :
    ‖(s.map (fun z => 1-z)).prod‖ ≤ exp ((1318*(g : ℝ)+488)/1000) := by
  apply (prod_bound s norm).trans
  apply exp_le_exp.mpr
  simp only [total, card, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [two, three, four]

/-- Numerical form of the degree-ten bound needed for X₁(17). -/
theorem genus_five_bound : exp ((1318*(5 : ℝ)+488)/1000) < 1241 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 1241)).mp
  have low := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1241/1024)
  rw [Real.log_div (by norm_num) (by norm_num), show (1024 : ℝ) = 2^10 by norm_num, Real.log_pow] at low
  norm_num at low ⊢
  linarith only [low, Real.log_two_gt_d9]

/-- Numerical form of the degree-fourteen bound needed for X₁(19). -/
theorem genus_seven_bound : exp ((1318*(7 : ℝ)+488)/1000) < 27759 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 27759)).mp
  have low := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 27759/16384)
  rw [Real.log_div (by norm_num) (by norm_num), show (16384 : ℝ) = 2^14 by norm_num, Real.log_pow] at low
  norm_num at low ⊢
  linarith only [low, Real.log_two_gt_d9]

end OggCES.WeilTwo
