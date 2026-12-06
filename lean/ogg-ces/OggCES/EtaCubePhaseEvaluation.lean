import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Evaluating the eighth root of unity in the cubed eta multiplier -/

namespace OggCES.J0.DyadicCharacter

/-- Evaluate the eighth-root exponential from its exponent modulo eight.
The quartic part is a power of `I`; changing the Jacobi sign contributes
four modulo eight. -/
theorem eta_cube_phase_evaluation (z o j : ℤ) (n : ℕ) (sign : j = 1 ∨ j = -1)
    (phase : (z : ZMod 8) = 2 * (o : ZMod 8) * n + 2 * ((j : ZMod 8) - 1)) :
    Complex.exp (((Real.pi : ℂ) * Complex.I / 4) * z) =
      (Complex.I ^ n) ^ o * (j : ℂ) := by
  have dvd : (8 : ℤ) ∣ z - (2 * o * n + 2 * (j - 1)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    rw [phase, sub_self]
  obtain ⟨k, hk⟩ := dvd
  have ez : z = 2 * o * n + 2 * (j - 1) + 8 * k := by linarith only [hk]
  let α : ℂ := (Real.pi : ℂ) * Complex.I / 4
  have e1 : Complex.exp (α * (2 * (o : ℂ) * n)) = (Complex.I ^ n) ^ o := by
    rw [show α * (2 * (o : ℂ) * n) = (o : ℂ) * ((n : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I)) by
      dsimp [α]; ring, Complex.exp_int_mul, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  have e2 : Complex.exp (α * (2 * ((j : ℂ) - 1))) = (j : ℂ) := by
    rcases sign with rfl | rfl
    · simp
    · push_cast
      rw [show α * (2 * ((-1 : ℂ) - 1)) = -((Real.pi : ℂ) * Complex.I) by dsimp [α]; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  have e3 : Complex.exp (α * (8 * (k : ℂ))) = 1 := by
    rw [show α * (8 * (k : ℂ)) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by dsimp [α]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  change Complex.exp (α * z) = _
  rw [ez]
  push_cast
  rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add, e1, e2, e3, mul_one]

end OggCES.J0.DyadicCharacter

