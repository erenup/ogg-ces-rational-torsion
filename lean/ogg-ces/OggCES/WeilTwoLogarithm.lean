import OggCES.WeilTwoPowerSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # A logarithmic upper bound for the first four Frobenius power sums over 𝔽₂ -/

noncomputable section
namespace OggCES.WeilTwo
open Real

private def major (t : ℝ) : ℝ :=
  (1318 + 79*(t^2-t-4) + 37*(t^3-7*t) + 9*(t^4-9*t^2+12))/1000

/-- Degree-four polynomials are bounded on each subinterval using their
Bernstein coefficients. The two arguments are distances to its endpoints. -/
private def quartic (a b c d e u v : ℝ) : ℝ :=
  a*v^4 + b*u*v^3 + c*u^2*v^2 + d*u^3*v + e*u^4

private theorem quartic_nonneg {a b c d e u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ quartic a b c d e u v := by
  dsimp [quartic]
  positivity

private theorem segment1 (t : ℝ) (lo : (-3) ≤ t) (hi : t ≤ (-9/4)) :
    (161/100) + (3-t)/5 - 1 ≤ major t := by
  apply sub_nonneg.mp
  calc
    0 ≤ quartic 6656 7616 4656 5420 2453 (t-(-3)) ((-9/4)-t) / 81000 :=
      div_nonneg (quartic_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (by norm_num)
    _ = _ := by unfold quartic major; ring

private theorem segment2 (t : ℝ) (lo : (-9/4) ≤ t) (hi : t ≤ (-3/2)) :
    (161/100) + (3-t)/5 - 1 ≤ major t := by
  apply sub_nonneg.mp
  calc
    0 ≤ quartic 2453 14204 31008 24464 5936 (t-(-9/4)) ((-3/2)-t) / 81000 :=
      div_nonneg (quartic_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (by norm_num)
    _ = _ := by unfold quartic major; ring

private theorem segment3 (t : ℝ) (lo : (-3/2) ≤ t) (hi : t ≤ (-1/2)) :
    (1387/1000) + (3-t)/4 - 1 ≤ major t := by
  apply sub_nonneg.mp
  calc
    0 ≤ quartic 339 2096 3502 1800 199 (t-(-3/2)) ((-1/2)-t) / 16000 :=
      div_nonneg (quartic_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (by norm_num)
    _ = _ := by unfold quartic major; ring

private theorem segment4 (t : ℝ) (lo : (-1/2) ≤ t) (hi : t ≤ (3/8)) :
    (1099/1000) + (3-t)/3 - 1 ≤ major t := by
  apply sub_nonneg.mp
  calc
    0 ≤ quartic 107776 652416 896640 423544 136371 (t-(-1/2)) ((3/8)-t) / 7203000 :=
      div_nonneg (quartic_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (by norm_num)
    _ = _ := by unfold quartic major; ring

private theorem segment5 (t : ℝ) (lo : (3/8) ≤ t) (hi : t ≤ (5/4)) :
    (1099/1000) + (3-t)/3 - 1 ≤ major t := by
  apply sub_nonneg.mp
  calc
    0 ≤ quartic 136371 667424 1628280 2215488 1183088 (t-(3/8)) ((5/4)-t) / 7203000 :=
      div_nonneg (quartic_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (by norm_num)
    _ = _ := by unfold quartic major; ring

private theorem segment6 (t : ℝ) (lo : (5/4) ≤ t) (hi : t ≤ 3) :
    (1099/1000) + (3-t)/3 - 1 ≤ major t := by
  apply sub_nonneg.mp
  calc
    0 ≤ quartic 73943 610380 1907568 2617280 1310976 (t-(5/4)) (3-t) / 7203000 :=
      div_nonneg (quartic_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (by norm_num)
    _ = _ := by unfold quartic major; ring

private theorem log_major {t : ℝ} (lo : -3 ≤ t) (hi : t < 3) : log (3-t) ≤ major t := by
  have tangent (z : ℝ) (hz : 0 < z) {c : ℝ} (hc : log z ≤ c) : log (3-t) ≤ c+(3-t)/z-1 := by
    have h := log_le_sub_one_of_pos (div_pos (sub_pos.mpr hi) hz)
    rw [log_div (sub_pos.mpr hi).ne' hz.ne'] at h
    linarith
  have h3 := tangent 3 (by norm_num) (show log 3 ≤ 1099/1000 by linarith [log_three_lt_d9])
  have h4 : log 4 ≤ 1387/1000 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    linarith [log_two_lt_d9]
  have h5 := tangent 5 (by norm_num) (show log 5 ≤ 161/100 by linarith [log_five_lt_d9])
  by_cases h₁ : t ≤ -9/4
  · exact h5.trans (segment1 t lo h₁)
  by_cases h₂ : t ≤ -3/2
  · exact h5.trans (segment2 t (le_of_not_ge h₁) h₂)
  by_cases h₃ : t ≤ -1/2
  · exact (tangent 4 (by norm_num) h4).trans (segment3 t (le_of_not_ge h₂) h₃)
  by_cases h₄ : t ≤ 3/8
  · exact h3.trans (segment4 t (le_of_not_ge h₃) h₄)
  by_cases h₅ : t ≤ 5/4
  · exact h3.trans (segment5 t (le_of_not_ge h₄) h₅)
  exact h3.trans (segment6 t (le_of_not_ge h₅) hi.le)

/-- A pointwise majorant for log |1−α| on the circle |α| = √2. Its three
nonconstant terms are the power-sum differences for the extensions 2/1, 3/1,
and 4/2. -/
theorem log_one_sub_le (z : ℂ) (norm : ‖z‖ = sqrt 2) :
    log ‖1-z‖ ≤ 659/1000 + (79/1000)*((z^2).re-z.re) +
      (37/1000)*((z^3).re-z.re) + (9/1000)*((z^4).re-(z^2).re) := by
  obtain ⟨lo, hi, ns, r2, r3, r4, _⟩ := real_power_formulas z norm
  have majorant := log_major (t := 2*z.re) (by linarith) hi
  rw [← ns, log_pow] at majorant
  rw [r2, r3, r4]
  unfold major at majorant
  push_cast at majorant
  linarith only [majorant]

end OggCES.WeilTwo
