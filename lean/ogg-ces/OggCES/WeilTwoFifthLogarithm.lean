import OggCES.WeilTwoPowerSums
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The fifth Frobenius power sum in the logarithmic class-number bound -/

noncomputable section
namespace OggCES.WeilTwo
open Real

private def major5 (t : ℝ) : ℝ :=
  (1258 + 92*(t^2-t-4) + 52*(t^3-7*t) + 21*(t^4-9*t^2+12) + 5*(t^5-10*t^3+19*t))/1000

private def quintic (a b c d e f u v : ℝ) : ℝ :=
  a*v^5 + b*u*v^4 + c*u^2*v^3 + d*u^3*v^2 + e*u^4*v + f*u^5

private theorem quintic_nonneg {a b c d e f u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ quintic a b c d e f u v := by
  unfold quintic
  positivity

private theorem part1 (t : ℝ) (lo : (-283/100) ≤ t) (hi : t ≤ (-5/6)) :
    (161/100) + (3-t)/5 - 1 ≤ major5 t := by
  apply sub_nonneg.mp
  calc
    0 ≤ quintic 2338781974011 143432380628010 88982126451000 66993795450000 44793423750000 2802312500000 (t-(-283/100)) ((-5/6)-t) / 15422831280599800 :=
      div_nonneg (quintic_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (by norm_num)
    _ = _ := by unfold quintic major5; ring

private theorem part2 (t : ℝ) (lo : (-5/6) ≤ t) (hi : t ≤ (1/4)) :
    (1099/1000) + (3-t)/3 - 1 ≤ major5 t := by
  apply sub_nonneg.mp
  calc
    0 ≤ quintic 1407136 34426992 110952144 129837816 57548610 7499547 (t-(-5/6)) ((1/4)-t) / 371293000 :=
      div_nonneg (quintic_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (by norm_num)
    _ = _ := by unfold quintic major5; ring

private theorem part3 (t : ℝ) (lo : (1/4) ≤ t) (hi : t ≤ (3/4)) :
    (917/1000) + (3-t)/(5/2) - 1 ≤ major5 t := by
  apply sub_nonneg.mp
  calc
    0 ≤ quintic 29497 143535 256938 207918 73421 8563 (t-(1/4)) ((3/4)-t) / 32000 :=
      div_nonneg (quintic_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (by norm_num)
    _ = _ := by unfold quintic major5; ring

private theorem part4 (t : ℝ) (lo : (3/4) ≤ t) (hi : t ≤ 3) :
    (347/500) + (3-t)/2 - 1 ≤ major5 t := by
  apply sub_nonneg.mp
  calc
    0 ≤ quintic 6515 125248 433088 1699136 3610624 2521088 (t-(3/4)) (3-t) / 59049000 :=
      div_nonneg (quintic_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (by norm_num)
    _ = _ := by unfold quintic major5; ring

private theorem log_major5 {t : ℝ} (lo : -283/100 ≤ t) (hi : t < 3) : log (3-t) ≤ major5 t := by
  have tangent (z : ℝ) (hz : 0 < z) {c : ℝ} (hc : log z ≤ c) : log (3-t) ≤ c+(3-t)/z-1 := by
    have h := log_le_sub_one_of_pos (div_pos (sub_pos.mpr hi) hz)
    rw [log_div (sub_pos.mpr hi).ne' hz.ne'] at h
    linarith
  by_cases h1 : t ≤ -5/6
  · exact (tangent 5 (by norm_num) (show log 5 ≤ 161/100 by linarith [log_five_lt_d9])).trans (part1 t lo h1)
  by_cases h2 : t ≤ 1/4
  · exact (tangent 3 (by norm_num) (show log 3 ≤ 1099/1000 by linarith [log_three_lt_d9])).trans
      (part2 t (le_of_not_ge h1) h2)
  by_cases h3 : t ≤ 3/4
  · have logRatio : log (5/2) ≤ 917/1000 := by
      rw [log_div (by norm_num) (by norm_num)]
      linarith [log_five_lt_d9, log_two_gt_d9]
    exact (tangent (5/2) (by norm_num) logRatio).trans (part3 t (le_of_not_ge h2) h3)
  exact (tangent 2 (by norm_num) (show log 2 ≤ 347/500 by linarith [log_two_lt_d9])).trans
    (part4 t (le_of_not_ge h3) hi.le)

/-- A pointwise upper bound for log |1−α| which also uses the fifth trace. -/
theorem log_one_sub_le_five (z : ℂ) (norm : ‖z‖ = sqrt 2) :
    log ‖1-z‖ ≤ 629/1000 + (92/1000)*((z^2).re-z.re) +
      (52/1000)*((z^3).re-z.re) + (21/1000)*((z^4).re-(z^2).re) + (5/1000)*((z^5).re-z.re) := by
  obtain ⟨lo, hi, ns, r2, r3, r4, r5⟩ := real_power_formulas z norm
  have h := log_major5 lo hi
  rw [← ns, log_pow] at h
  rw [r2, r3, r4, r5]
  unfold major5 at h
  push_cast at h
  linarith only [h]

end OggCES.WeilTwo
