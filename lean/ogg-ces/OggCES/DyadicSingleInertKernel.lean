import OggCES.QuadraticSingleInertLevel
import OggCES.QuadraticRealizedKernel

/-! # The quadratic kernel at odd levels with at most one inert prime divisor -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier IntegralFourier FourierDivisor CubicCharacter PadicDisc LargePrime

/-- At an odd level with at most one distinct prime divisor congruent to
three modulo four, a tower square factors over the rational function field
up to a rational modular unit of zero binary pattern and the elliptic factor. -/
theorem quadratic_kernel_single_inert {N : ℕ} (np : 0 < N) (odd : Odd N)
    (unique : AtMostOneInertPrime N) (f : Functions N) {x : tower}
    (power : x ^ 2 = fieldEmbedding N f.toMul.val) :
    ∃ (u : Functions N) (k : ℕ) (c : ℚˣ) (h : Functions N),
      openDivisor np.ne' u = 0 ∧ rationalFourierPattern 2 N u = 0 ∧ k ≤ 1 ∧
      f = Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c) +
        u + k • jMinus1728 N + 2 • h :=
  quadratic_kernel_of_character_units np odd (quadraticUnit_of_single_inert np odd unique) f power

/-- For functions having even open divisor at these levels, the congruence
tower contains a square root exactly when the binary Euler pattern is zero.
Under either condition, the function is a rational modular unit times a
square of a rational function. -/
theorem single_inert_tower_square_criterion {N : ℕ} (np : 0 < N) (odd : Odd N)
    (unique : AtMostOneInertPrime N) (f : Functions N) (div : Allowed (openDivisor np.ne') 2 f) :
    ((∃ x : tower, x ^ 2 = fieldEmbedding N f.toMul.val) ↔ rationalFourierPattern 2 N f = 0) ∧
    (rationalFourierPattern 2 N f = 0 → Splits (openDivisor np.ne') 2 f) := by
  refine ⟨⟨?_, tower_square_of_zero_pattern np f div⟩, ?_⟩
  · rintro ⟨x, power⟩
    obtain ⟨u, k, c, h, _, zero, _, fac⟩ := quadratic_kernel_single_inert np odd unique f power
    simp only [fac, map_add, map_nsmul, rational_constant_pattern, zero,
      (j_minus_1728_unitPart_square _).2, nsmul_zero, zero_add]
    ext n
    simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
  · intro zero
    obtain ⟨x, power⟩ := tower_square_of_zero_pattern np f div zero
    obtain ⟨u, k, c, h, unit, _, _, fac⟩ := quadratic_kernel_single_inert np odd unique f power
    exact split_of_tame_factorization (δ := 1) np div unit (by simpa only [one_nsmul] using fac)

/-- Realizing the binary Euler pattern by a rational modular unit is
necessary and sufficient for rational unit-times-square factorization. -/
theorem single_inert_splits_iff_realized {N : ℕ} (np : 0 < N) (odd : Odd N)
    (unique : AtMostOneInertPrime N) (f : Functions N) (div : Allowed (openDivisor np.ne') 2 f) :
    Splits (openDivisor np.ne') 2 f ↔
      ∃ u : Functions N, openDivisor np.ne' u = 0 ∧ rationalFourierPattern 2 N u = rationalFourierPattern 2 N f := by
  constructor
  · rintro ⟨u, h, du, rfl⟩
    refine ⟨u, du, ?_⟩
    ext n
    simp [map_nsmul, nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
  rintro ⟨u, du, pu⟩
  obtain ⟨D, hD⟩ := div
  have subDiv : Allowed (openDivisor np.ne') 2 (f - u) :=
    ⟨D, by rw [map_sub, du, sub_zero, hD]⟩
  have zero : rationalFourierPattern 2 N (f - u) = 0 := by rw [map_sub, pu, sub_self]
  obtain ⟨v, h, dv, fac⟩ := (single_inert_tower_square_criterion np odd unique (f - u) subDiv).2 zero
  exact ⟨u + v, h, by rw [map_add, du, dv, add_zero], by rw [← sub_add_cancel f u, fac]; abel⟩

end OggCES.J0.DyadicCharacter

