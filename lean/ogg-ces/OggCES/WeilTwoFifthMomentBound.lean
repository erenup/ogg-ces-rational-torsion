import OggCES.WeilTwoFifthLogarithm
import OggCES.WeilTwoMomentBound

/-! # The five-power-sum estimate for genus twelve at the prime two -/

noncomputable section
namespace OggCES.WeilTwo
open Real

/-- Taking account also of the rational points over the degree-five extension
gives a sharper class-number bound in genus twelve. -/
theorem five_moment_bound (s : Multiset ℂ) (g : ℕ) (card : s.card = 2*g)
    (norm : ∀ z ∈ s, ‖z‖ = sqrt 2)
    (powers : ∀ i j : ℕ, 0 < i → 0 < j → i ∣ j → tracePower s j-tracePower s i ≤ (2 : ℝ)^j-2^i) :
    ‖(s.map (fun z => 1-z)).prod‖ ≤ exp ((1258*(g : ℝ)+898)/1000) := by
  let w (z : ℂ) := 629/1000 + (92/1000)*((z^2).re-z.re) + (52/1000)*((z^3).re-z.re) +
    (21/1000)*((z^4).re-(z^2).re) + (5/1000)*((z^5).re-z.re)
  let S (t : Multiset ℂ) := (t.card : ℝ)*(629/1000) + (92/1000)*(tracePower t 2-tracePower t 1) +
    (52/1000)*(tracePower t 3-tracePower t 1) + (21/1000)*(tracePower t 4-tracePower t 2) +
    (5/1000)*(tracePower t 5-tracePower t 1)
  have sum (t : Multiset ℂ) : (t.map w).sum = S t := by
    induction t using Multiset.induction_on with
    | empty => simp [S, tracePower]
    | cons z t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, S, w, trace_cons, pow_one,
        Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      ring
  apply (norm_prod_le_exp_sum s w (fun z hz => log_one_sub_le_five z (norm z hz))).trans
  apply exp_le_exp.mpr
  rw [sum]
  simp only [S, card, Nat.cast_mul, Nat.cast_ofNat]
  have two := powers 1 2 (by decide) (by decide) (by decide)
  have three := powers 1 3 (by decide) (by decide) (by decide)
  have four := powers 2 4 (by decide) (by decide) (by decide)
  have five := powers 1 5 (by decide) (by decide) (by decide)
  linarith only [two, three, four, five]

theorem genus_twelve_bound : exp ((1258*(12 : ℝ)+898)/1000) < 9406793 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 9406793)).mp
  have low := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9406793/8388608)
  rw [Real.log_div (by norm_num) (by norm_num), show (8388608 : ℝ) = 2^23 by norm_num, Real.log_pow] at low
  norm_num at low ⊢
  linarith only [low, Real.log_two_gt_d9]

end OggCES.WeilTwo
