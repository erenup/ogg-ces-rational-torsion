import OggCES.DyadicEtaTwistPatterns
import OggCES.DyadicJShiftFourier
import OggCES.GammaZeroHeckeRelation

/-! # The good-prime recurrence for twisted Euler patterns and simultaneous depletion -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IntegralFourier FourierDivisor PadicDisc LargePrime

/-- Lemma H7. Membership of the rational factor in A♯ is written as evenness
of its open divisor after a power of j−1728 is removed. -/
theorem twisted_good_prime_pattern {N : ℕ} (np : 0 < N) (f : Functions N)
    (sharp : ∃ j : ℤ, Allowed (openDivisor np.ne') 2 (f - j • jMinus1728 N))
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) {s : ℕ} (sp : s.Prime) (good : ¬ s ∣ N)
    (n : ℕ) :
    (rationalFourierPattern 2 N f + twistPattern N c) (n*s) =
      (rationalFourierPattern 2 N f + twistPattern N c) n := by
  obtain ⟨j, hj⟩ := sharp
  let _ : NeZero N := ⟨np.ne'⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [zero_mul]
  have step := UpstreamModular.gammaZero_hecke_relation N 2 _ hj s sp good n hn
  rw [map_sub, map_zsmul, (j_minus_1728_unitPart_square N).2, zsmul_zero, sub_zero] at step
  have hc := sp.coprime_iff_not_dvd.mpr good
  simp only [Pi.add_apply, step, twistPattern_gcd np c w, hc.gcd_mul_right_cancel n]

/-- The nontrivial-level base of the induction in §10. Once the rational factor lies
in A♯, simultaneous depletion at every squared prime of the level gives a weight-zero
eta product with exactly the twisted Euler exponents. -/
theorem twisted_fully_depleted_eta_pattern {N : ℕ} (np : 0 < N) (one : N ≠ 1) (odd : Odd N)
    (squares : ∀ p : ℕ, p.Prime → p ∣ N → p^2 ∣ N) (f : Functions N)
    (sharp : ∃ j : ℤ, Allowed (openDivisor np.ne') 2 (f - j • jMinus1728 N))
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (dep : ∀ p : ℕ, p.Prime → p ∣ N → patternU p (rationalFourierPattern 2 N f + twistPattern N c) = 0) :
    ∃ a : ℕ → ℤ, (∑ d ∈ N.divisors, a d) = 0 ∧ twistPattern N a = rationalFourierPattern 2 N f + twistPattern N c := by
  let e := rationalFourierPattern 2 N f + twistPattern N c
  have notTwo (p : ℕ) (d : p ∣ N) : p ≠ 2 := by
    obtain ⟨k, hk⟩ := odd.of_dvd_nat d
    omega
  have depleted (p : ℕ) (pr : p.Prime) (pd : p ∣ N) : Depleted p e := fun n _ ↦ congrFun (dep p pr pd) n
  obtain ⟨p, pr, pd⟩ := Nat.exists_prime_and_dvd one
  have top : e N = 0 := square_zero pr (notTwo p pd) (depleted p pr pd) np (squares p pr pd)
  apply (etaTwist_pattern_iff np e).mpr
  refine ⟨e, top, fun n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.gcd_zero_left, top]
    rfl
  exact gcd_of_depleted_factors e hn (fun s sp good m _ ↦ twisted_good_prime_pattern np f sharp c w sp good m)
    (fun q qr _ qd ↦ ⟨notTwo q qd, squares q qr qd, depleted q qr qd⟩)

end OggCES.J0.DyadicCharacter

