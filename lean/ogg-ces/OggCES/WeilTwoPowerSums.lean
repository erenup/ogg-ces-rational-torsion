import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace OggCES.WeilTwo
open Real

/-- Real Frobenius power sums through degree five on the circle of radius √2.
The norm identity gives the factor in the Jacobian order. -/
theorem real_power_formulas (z : ℂ) (norm : ‖z‖ = sqrt 2) :
    -283/100 ≤ 2*z.re ∧ 2*z.re < 3 ∧ ‖1-z‖^2 = 3-2*z.re ∧
      (z^2).re = 2*z.re^2-2 ∧ (z^3).re = 4*z.re^3-6*z.re ∧
      (z^4).re = 8*z.re^4-16*z.re^2+4 ∧ (z^5).re = 16*z.re^5-40*z.re^3+20*z.re := by
  have square : z.re^2 + z.im^2 = 2 := by
    calc
      _ = ‖z‖^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      _ = 2 := by rw [norm, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have im2 : z.im^2 = 2-z.re^2 := by linarith
  have range : |z.re| < 283/200 := (Complex.abs_re_le_norm _).trans_lt (norm.trans_lt
    (by nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]))
  obtain ⟨lo, hi⟩ := abs_lt.mp range
  have ns : ‖1-z‖^2 = 3-2*z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    nlinarith only [square]
  have r2 : (z^2).re = 2*z.re^2-2 := by
    calc
      _ = z.re^2-z.im^2 := by simp [pow_succ, Complex.mul_re]
      _ = _ := by rw [im2]; ring
  have r3 : (z^3).re = 4*z.re^3-6*z.re := by
    calc
      _ = z.re^3-3*z.re*z.im^2 := by simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
      _ = _ := by rw [im2]; ring
  have r4 : (z^4).re = 8*z.re^4-16*z.re^2+4 := by
    calc
      _ = z.re^4-6*z.re^2*z.im^2+(z.im^2)^2 := by simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
      _ = _ := by rw [im2]; ring
  have r5 : (z^5).re = 16*z.re^5-40*z.re^3+20*z.re := by
    calc
      _ = z.re^5-10*z.re^3*z.im^2+5*z.re*(z.im^2)^2 := by simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
      _ = _ := by rw [im2]; ring
  exact ⟨by linarith, by linarith, ns, r2, r3, r4, r5⟩

end OggCES.WeilTwo
