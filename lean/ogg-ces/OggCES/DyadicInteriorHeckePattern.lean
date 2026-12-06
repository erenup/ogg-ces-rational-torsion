import OggCES.DyadicTwistedHeckePattern
import OggCES.DyadicEllipticInterior
import OggCES.QuadraticDirichletRestriction
import OggCES.CubicNormThreeSplit

/-! # Good-prime recurrences from the analytic orders on the upper half-plane -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CubicCharacter CubicDescent IntegralFourier FourierDivisor LargePrime PadicDisc

/-- Pull back to a level with no elliptic stabilizer of order two, chosen coprime to
the Hecke prime. Pullback preserves the analytic orders and the Fourier expansion. -/
theorem even_interior_good_prime {N : ℕ} (np : 0 < N) (f : Functions N)
    (inside : InteriorMultiple 2 f) {s : ℕ} (sp : s.Prime) (good : ¬s ∣ N) (n : ℕ) :
    rationalFourierPattern 2 N f (n*s) = rationalFourierPattern 2 N f n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [zero_mul]
  have aux : ∃ b : ℕ, 0 < b ∧ ¬s ∣ b ∧ ¬∃ a : ZMod (b*N), a^2 = -1 := by
    by_cases h : s = 3
    · subst s
      exact ⟨4, by decide, by decide, no_root_neg_one_of_four (dvd_mul_right ..)⟩
    · exact ⟨3, by decide, fun d ↦ h ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_three).mp d),
        no_root_neg_one_of_inert (p:=3) (dvd_mul_right ..) (by decide)⟩
  obtain ⟨b, bp, bs, noRoot⟩ := aux
  let ℒ := b*N
  have lp : 0 < ℒ := Nat.mul_pos bp np
  let _ : NeZero ℒ := ⟨lp.ne'⟩
  have lev : N ∣ ℒ := dvd_mul_left .. 
  let F := Forgetful.pullFunctions lev f
  have order : InteriorMultiple 2 F := by
    intro z
    simpa only [F, fieldEmbedding_pullFunctions] using inside z
  have div := (open_iff_even_interior lp noRoot F).mpr order
  have high : ¬s ∣ ℒ := fun h ↦ (sp.dvd_mul.mp h).elim bs good
  have step := UpstreamModular.gammaZero_hecke_relation ℒ 2 F div s sp high n hn
  simpa only [F, pattern_forget] using step

theorem twisted_even_interior_good_prime {N : ℕ} (np : 0 < N) (f : Functions N)
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    {s : ℕ} (sp : s.Prime) (good : ¬s ∣ N) (n : ℕ) :
    (rationalFourierPattern 2 N f + twistPattern N c) (n*s) =
      (rationalFourierPattern 2 N f + twistPattern N c) n := by
  simp only [Pi.add_apply, even_interior_good_prime np f inside sp good n, twistPattern_gcd np c w,
    (sp.coprime_iff_not_dvd.mpr good).gcd_mul_right_cancel n]

end OggCES.J0.DyadicCharacter

