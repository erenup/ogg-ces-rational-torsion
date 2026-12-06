import OggCES.DyadicDedekindDilation
import OggCES.DyadicModularCharacter

/-! # The Jacobi symbol and quartic exponent in the phase of an eta quotient -/

namespace OggCES.J0.DyadicCharacter

private theorem sign_terms : ∀ t C : ZMod 8, t ^ 2 = 1 → C ^ 2 = 1 →
    ∀ j k : ZMod 8, (j = 1 ∨ j = -1) → (k = 1 ∨ k = -1) →
    2 * (k * (j - t)) = 2 * (1 - t) + C * (2 * (j - 1)) := by decide

private theorem quartic_at_odd_lower : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    c ^ 2 = 1 → quarticFormula a b c d = c * (a + d + 1) := by decide

private theorem even_coefficient : ∀ t x y : ZMod 8, t ^ 2 = 1 →
    ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) x = ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) y →
    (1 - t) * x = (1 - t) * y := by decide

/-- For an odd level and odd positive lower entry, the eta phase modulo
eight is the quartic exponent times `1 − t`, with the additional sign
given by the Jacobi symbol of the lower right entry modulo `t`. -/
theorem dilation_phase_quartic_jacobi {t c : ℕ} (tp : 0 < t) (cp : 0 < c)
    (ot : Odd t) (oc : Odd c) (a b d : ℤ) (det : a * d - b * ((t * c : ℕ) : ℤ) = 1) :
    ∃ z : ℤ, dilationPhase t c a d = (z : ℚ) ∧ (z : ZMod 8) =
      (1 - t) * (quarticFormula a b ((t * c : ℕ) : ZMod 4) d).val +
        2 * ((jacobiSym d t : ZMod 8) - 1) := by
  obtain ⟨w, hw⟩ := dilation_phase_integral tp cp a b d det
  let z : ℤ := (Nat.gcd (t - 1) 12 : ℕ) * w
  have hz : dilationPhase t c a d = (z : ℚ) := by simpa only [z, Int.cast_mul, Int.cast_natCast] using hw
  let C : ZMod 8 := (t : ZMod 8) * c
  let j : ZMod 8 := jacobiSym d t
  let k : ZMod 8 := jacobiSym d c
  let H : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
  let q := quarticFormula a b ((t * c : ℕ) : ZMod 4) d
  have co : IsCoprime d ((t * c : ℕ) : ℤ) := ⟨a, -b, by linarith only [det]⟩
  have unitSign (s : ℕ) (ds : s ∣ t * c) : (jacobiSym d s : ZMod 8) = 1 ∨ (jacobiSym d s : ZMod 8) = -1 := by
    have cs : IsCoprime d (s : ℤ) := co.of_isCoprime_of_dvd_right (by exact_mod_cast ds)
    rcases jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp cs) with h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  have ts := odd_square_mod_eight ot
  have cs : C ^ 2 = 1 := by rw [show C = _ from rfl, mul_pow, ts, odd_square_mod_eight oc, one_mul]
  have terms := sign_terms _ C ts cs j k (unitSign t (dvd_mul_right t c)) (unitSign c (dvd_mul_left c t))
  have phase := dilation_phase_mod_eight tp cp ot oc a b d z det hz
  rw [jacobiSym.mul_right' d tp.ne' cp.ne'] at phase
  have phase' : C * z = (1 - t) * (a + d - 1) + 2 * (j * k - t * k) := by
    simpa only [C, j, k, Int.cast_mul] using phase
  have ar : C * z = (1 - t) * (a + d + 1) + C * (2 * (j - 1)) := by
    rw [phase', show j * k - t * k = k * (j - t) by ring, terms]
    ring
  have det4 : (a : ZMod 4) * d - b * ((t * c : ℕ) : ZMod 4) = 1 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
      congrArg (fun n : ℤ ↦ (n : ZMod 4)) det
  have hc4 : (((t * c : ℕ) : ZMod 4)) ^ 2 = 1 := by
    have eqn := congrArg H cs
    simpa only [C, map_pow, map_mul, map_natCast, map_one, Nat.cast_mul] using eqn
  have congr : H (C * (a + d + 1)) = H (q.val : ZMod 8) := by
    simp only [C, map_mul, map_add, map_intCast, map_natCast, map_one, ZMod.natCast_zmod_val, q]
    simpa only [Nat.cast_mul] using (quartic_at_odd_lower _ _ _ _ det4 hc4).symm
  have coeff := even_coefficient _ _ _ ts congr
  refine ⟨z, hz, ?_⟩
  change (z : ZMod 8) = (1 - t) * (q.val : ZMod 8) + 2 * (j - 1)
  calc
    (z : ZMod 8) = C * (C * z) := by rw [← mul_assoc, ← pow_two, cs, one_mul]
    _ = (1 - t) * (C * (a + d + 1)) + 2 * (j - 1) := by
      rw [ar, mul_add, ← mul_assoc C C, ← pow_two, cs, one_mul]
      ring
    _ = _ := by rw [coeff]

end OggCES.J0.DyadicCharacter

