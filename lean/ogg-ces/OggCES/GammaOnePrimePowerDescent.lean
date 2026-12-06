import OggCES.GammaOneNormOrders
import OggCES.GammaOneNormRootDescent

/-! # Prime-power descent of modular functions with divisible interior orders -/

noncomputable section

namespace OggCES.J1.Dilation

open CongruenceSubgroup ModularGroup ModularCurve OggCES.J0 CongruenceFourier OggCES.J1.Fourier

/-- The lower function in prime-power descent retains divisibility of the orders at every
upper-half-plane point. The root hypothesis is in the original Fourier coordinate. -/
theorem descent_of_translated_power {p M n : ℕ} [Fact p.Prime] [NeZero M] [NeZero (p*M)]
    (level : p ∣ M) {k : ℕ} (pk : p*M = p^(k+1)) (hn : 0 < n) (cop : p.Coprime n)
    (f : (x1FunctionField (p*M))ˣ) (orders : InteriorOrdersDivisible (p*M) n f.val)
    (root : ∃ y : tower, y^n =
      rationalShift (Fact.out : p.Prime).pos (towerEmbedding (p*M) f.val).val /
      (towerEmbedding (p*M) f.val).val) :
    ∃ g : x1FunctionField M, g ≠ 0 ∧ InteriorOrdersDivisible M n g ∧
      ∃ c : ℚ, c ≠ 0 ∧ ∃ h : x1FunctionField (p*M), h ≠ 0 ∧
        f.val = (c : x1FunctionField (p*M)) * dilationPull (Fact.out : p.Prime).pos g * h^n := by
  let hp := (Fact.out : p.Prime).pos
  let e := (p^2).gcdA n
  obtain ⟨y, hy⟩ := root
  refine ⟨(degeneracyNorm hp level f.val)^e, zpow_ne_zero _ (Units.map (degeneracyNorm hp level) f).ne_zero,
    degeneracyNorm_preserves_interior_orders hp level f.ne_zero orders e, ?_⟩
  exact descent_of_translation_root level pk hn cop f (translated_root_to_parabolic hp hy)

/-- Conversely a factorization over the arithmetic fields gives an explicit tower root of the
translation quotient, by taking the quotient of translates of the upper-level factor. -/
theorem translated_power_of_descent {r M n : ℕ} [NeZero M] [NeZero (r*M)] (hr : 0 < r)
    {f h : x1FunctionField (r*M)} {g : x1FunctionField M} {c : ℚ} (hf : f ≠ 0)
    (decomp : f = (c : x1FunctionField (r*M)) * dilationPull hr g * h^n) :
    ∃ y : tower, y^n = rationalShift hr (towerEmbedding (r*M) f).val /
      (towerEmbedding (r*M) f).val := by
  let E := (slashFixed (Gamma1 (r*M))).subtype.comp (towerEmbedding (r*M))
  let H := E h
  let G := E (dilationPull hr g)
  let S := rationalShift hr
  have invG : S G = G := by
    apply (towerDivide hr).injective
    change towerDivide hr (rationalShift hr (towerEmbedding (r*M) (dilationPull hr g)).val) =
      towerDivide hr (towerEmbedding (r*M) (dilationPull hr g)).val
    rw [divide_shift,divide_dilationPull]
    exact (towerEmbedding M g).property T (gammaOne_entries.mpr (by simp [T]))
  have eqn : E f = (c : tower) * G * H^n := by
    rw [decomp, map_mul, map_mul, map_pow, map_ratCast]
  have nx : E f ≠ 0 := (map_ne_zero _).mpr hf
  have nb : (c : tower)*G ≠ 0 := fun bad ↦ nx (by rw [eqn, bad, zero_mul])
  refine ⟨S H / H, ?_⟩
  change (S H / H)^n = S (E f) / E f
  rw [div_pow, eqn, map_mul, map_mul, map_pow, map_ratCast, invG]
  exact (mul_div_mul_left _ _ nb).symm

/-- For a function with divisible interior orders at prime-power level, the existence of a
congruence translation root is equivalent to descent with the same order condition below. -/
theorem translated_power_iff_descent {p M n : ℕ} [Fact p.Prime] [NeZero M] [NeZero (p*M)]
    (level : p ∣ M) {k : ℕ} (pk : p*M = p^(k+1)) (hn : 0 < n) (cop : p.Coprime n)
    (f : (x1FunctionField (p*M))ˣ) (orders : InteriorOrdersDivisible (p*M) n f.val) :
    (∃ y : tower, y^n = rationalShift (Fact.out : p.Prime).pos (towerEmbedding (p*M) f.val).val /
      (towerEmbedding (p*M) f.val).val) ↔
    ∃ g : x1FunctionField M, g ≠ 0 ∧ InteriorOrdersDivisible M n g ∧
      ∃ c : ℚ, c ≠ 0 ∧ ∃ h : x1FunctionField (p*M), h ≠ 0 ∧
        f.val = (c : x1FunctionField (p*M)) * dilationPull (Fact.out : p.Prime).pos g * h^n := by
  refine ⟨descent_of_translated_power level pk hn cop f orders, ?_⟩
  rintro ⟨g, _, _, c, _, h, _, eqn⟩
  exact translated_power_of_descent (Fact.out : p.Prime).pos f.ne_zero eqn

end OggCES.J1.Dilation
