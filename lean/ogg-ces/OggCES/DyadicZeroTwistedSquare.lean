import OggCES.DyadicTwistedEighthRational
import OggCES.OrdinaryCompositeCDT
import OggCES.TowerConstantRadicals

/-! # Zero twisted pattern and a square root in the congruence field -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open PowerSeries CongruenceFourier CubicCharacter CubicDescent IntegralFourier FourierDivisor PadicDisc

/-- The converse to the binary square-pattern implication for twisted functions.
The eighth power on level 8N gives a rational sixteenth-root problem. At 2
the normalized width-eight unit is a square by hypothesis. -/
theorem tower_square_of_twisted_pattern_zero {N : ℕ} (np : 0 < N) (odd : Odd N) (f : Functions N)
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (zero : rationalFourierPattern 2 N f + twistPattern N c = 0) :
    ∃ y : tower, y^2 = twistedValue np odd f c w := by
  have ep : 0 < 8 := by decide
  have lp := Nat.mul_pos ep np
  obtain ⟨a, allowed, fac, expan⟩ := rational_sixteenth_radicand np odd f inside c w
  have nz : a.toMul.val.val ≠ 0 := fun h ↦ a.toMul.ne_zero (Subtype.ext h)
  let t := twistedWidthEight f c
  let z := (padic 2 (Additive.ofMul t)).toMul
  have pat : Weierstrass.pattern 2 (Additive.ofMul z) = 0 := by
    change Weierstrass.pattern 2 (padic 2 (Additive.ofMul (twistedWidthEight f c))) = _
    rw [twistedWidthEight_pattern, zero]
    funext n
    simp [patternB]
  obtain ⟨H, h0, h2⟩ := (EulerRoot.padic_root_iff_pattern_zero 2 _ (Weierstrass.constant_unitPart z)).mpr pat
  let P := Units.map (specialize ℤ_[2]).toMonoidHom
  have expansion : fourierUnit 2 a.toMul.val nz = z^8 := by
    rw [show fourierUnit 2 a.toMul.val nz = P (fourier (8*N) a).toMul from Units.ext rfl, expan, map_pow]
    rfl
  have units (p : ℕ) [pr : Fact p.Prime] (dv : p ∣ 16) : ∃ U : Weierstrass.Series p, constantCoeff U = 1 ∧
      U^16 = (Weierstrass.unitPart (fourierUnit p a.toMul.val nz)).val := by
    have d : p ∣ 2 := pr.out.dvd_of_dvd_pow (show p ∣ 2^4 from dv)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq pr.out Nat.prime_two).mp d
    refine ⟨H, h0, ?_⟩
    rw [show 16 = 2*8 by decide, pow_mul, h2, expansion, map_pow, Units.val_pow_eq_pow_val]
  obtain ⟨b, hb⟩ := Composite.tower_root_of_local_units CDT.WeakFields.integerCDT lp (by decide : 0 < 16) a.toMul.val nz
    ((openDivisor_multiple_iff lp.ne' a 16).mp allowed) units
  have root : (towerDivide ep b)^16 = (twistedValue np odd f c w)^8 := by
    rw [← map_pow, hb]
    exact fac
  exact square_of_sixteenth_eq_eighth (twisted_value_ne_zero np odd f c w) root

end OggCES.J0.DyadicCharacter

