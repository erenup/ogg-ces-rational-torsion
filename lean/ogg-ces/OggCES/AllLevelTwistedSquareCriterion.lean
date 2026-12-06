import OggCES.RationalTowerSquareFraction
import OggCES.AllLevelZeroTwistedSquare
import OggCES.DyadicTowerMultiplier

/-! # The binary Fourier criterion for tower squares at all levels -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier IntegralFourier CubicCharacter CubicDescent PadicDisc FourierDivisor LargePrime
  OggCES.CDT.WeakFields

private theorem patternB_zero_reflects {r : ℕ} (hr : 0 < r) {e : ℕ → ZMod 2}
    (h : patternB r e = 0) : e = 0 := by
  funext n
  simpa only [patternB, if_pos (dvd_mul_left r n), Nat.mul_div_cancel _ hr, Pi.zero_apply]
    using congrFun h (n*r)

set_option maxHeartbeats 1000000 in
/-- A square in the congruence tower has trivial binary pattern at every width
where it is represented by a fraction of integral power series. -/
theorem fraction_pattern_zero_of_tower_square {w : ℕ} (hw : 0 < w) (f : Kˣ) (x : tower)
    (power : x.val^2 = integerFractionAt hw f.val) :
    Weierstrass.pattern 2 (padic 2 (Additive.ofMul f)) = 0 := by
  obtain ⟨⟨r, hr⟩, q, b, fac⟩ := rational_fraction_of_tower_square hw f x power
  let P := (Weierstrass.pattern 2).comp (padic 2)
  let shifted := Units.map (substitute r hr.ne').toMonoidHom f
  have scalar : P (Additive.ofMul (Units.map (algebraMap ℚ K).toMonoidHom q)) = 0 :=
    rational_constant_pattern 2 1 q
  have zero : P (Additive.ofMul shifted) = 0 := by
    have e : shifted = Units.map (algebraMap ℚ K).toMonoidHom q * b^2 := fac
    rw [e, ofMul_mul, ofMul_pow, map_add, map_nsmul, scalar, zero_add]
    ext i
    simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
  let z := (padic 2 (Additive.ofMul f)).toMul
  have spec : (padic 2 (Additive.ofMul shifted)).toMul =
      Units.map (Weierstrass.expandFrac 2 r hr.ne').toMonoidHom z := by
    apply Units.ext
    exact specialize_substitute 2 r hr.ne' f.val
  have pat : P (Additive.ofMul shifted) = patternB r (Weierstrass.pattern 2 (padic 2 (Additive.ofMul f))) := by
    change EulerRoot.pattern 2 (Weierstrass.unitPart (padic 2 (Additive.ofMul shifted)).toMul).val = _
    rw [spec, Weierstrass.unitPart_expand z r hr.ne']
    exact EulerRoot.pattern_expand 2 r hr.ne' _ (Weierstrass.constant_unitPart z)
  exact patternB_zero_reflects hr (pat.symm.trans zero)

/-- The untwisted square criterion on every rational modular curve. -/
theorem rational_tower_square_iff_zero_pattern {N : ℕ} (np : 0 < N) (f : Functions N)
    (div : Allowed (openDivisor np.ne') 2 f) :
    (∃ x : tower, x^2 = fieldEmbedding N f.toMul.val) ↔ rationalFourierPattern 2 N f = 0 := by
  refine ⟨?_, tower_square_of_zero_pattern np f div⟩
  rintro ⟨x, power⟩
  exact fraction_pattern_zero_of_tower_square one_pos (fourier N f).toMul x (congrArg Subtype.val power)

/-- The necessary direction for an eta-twisted function uses only its Fourier fraction. -/
theorem etaTwisted_pattern_zero_of_square {N : ℕ} (np : 0 < N) (f : Functions N)
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) {x : tower}
    (power : x^2 = etaTwistedFunction np f c w) : rationalFourierPattern 2 N f + twistPattern N c = 0 := by
  have eqn : x.val^2 = integerFractionAt (w:=8) (by decide) (twistedWidthEight f c).val :=
    (congrArg Subtype.val power).trans (etaTwistedFunction_expansion np f c w).symm
  have h := fraction_pattern_zero_of_tower_square (by decide : 0 < 8) (twistedWidthEight f c) x eqn
  rw [twistedWidthEight_pattern] at h
  exact patternB_zero_reflects (by decide) h

/-- At every positive level, a twisted function of even interior order has a
square root in the entire congruence tower exactly when its binary pattern vanishes. -/
theorem etaTwisted_square_iff_zero_pattern {N : ℕ} (np : 0 < N) (f : Functions N)
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    (∃ x : tower, x^2 = etaTwistedFunction np f c w) ↔
      rationalFourierPattern 2 N f + twistPattern N c = 0 :=
  ⟨fun ⟨_, h⟩ ↦ etaTwisted_pattern_zero_of_square np f c w h,
    etaTwisted_square_of_zero_pattern np f inside c w⟩

end OggCES.J0.DyadicCharacter

