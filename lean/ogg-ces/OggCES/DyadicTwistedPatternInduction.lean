import OggCES.DyadicTwistedPatternMatching
import OggCES.DyadicTwistedInductionBase

/-! # Proposition ind2: every twisted pattern at an odd level is an eta pattern -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CubicDescent IntegralFourier LargePrime PadicDisc

/-- The induction parameter counts the unstripped factor M. Each new depleted
prime moves its square into the auxiliary factor, decreasing M on both branches. -/
theorem eta_pattern_of_auxiliary (M : ℕ) : ∀ a L, L = M*a → 0 < L → Odd L →
    ∀ e, TwistedPatternAt L e → Auxiliary a e → EtaPatternAt L e := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro a L hL lp odd e te aux
    have mp : 0 < M := Nat.pos_of_mul_pos_right (hL ▸ lp)
    by_cases newPrime : ∃ r, r.Prime ∧ r ∣ L ∧ ¬r ∣ a
    · obtain ⟨r, pr, rl, ra⟩ := newPrime
      let _ : Fact r.Prime := ⟨pr⟩
      have ro := odd.of_dvd_nat rl
      have r2 : r ≠ 2 := by obtain ⟨k, hk⟩ := ro; omega
      have rm : r ∣ M := (pr.dvd_mul.mp (hL ▸ rl)).resolve_right ra
      have lt := Nat.div_lt_self mp pr.one_lt
      have highaux : Auxiliary (r^2*a) (depletion r e) := by
        intro q qr qd
        rcases qr.dvd_mul.mp qd with rq | qa
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq qr pr).mp (qr.dvd_of_dvd_pow rq)
          exact ⟨r2, dvd_mul_right .., fun n _ ↦ congrFun (patternU_depletion e qr.pos (cast_ne_zero_of_prime qr r2)) n⟩
        · obtain ⟨q2, qsq, qtd⟩ := aux q qr qa
          exact ⟨q2, dvd_mul_of_dvd_right qsq _, depleted_depletion qr pr (fun h ↦ ra (h ▸ qa)) r2 e qtd⟩
      have highlevel : r*L = (M/r)*(r^2*a) := by
        calc
          _ = r*((M/r)*r*a) := by rw [Nat.div_mul_cancel rm, hL]
          _ = _ := by ring
      have highpos := Nat.mul_pos pr.pos lp
      have high := ih (M/r) lt _ _ highlevel highpos (ro.mul odd) _ (te.deplete lp ro rl) highaux
      obtain ⟨ε, _, shape⟩ := (etaTwist_pattern_iff highpos _).mp high
      have off (n) (rn : ¬r ∣ n) : e n = ε (n.gcd L) := by
        simpa only [depletion_of_not_dvd e rn, (pr.coprime_iff_not_dvd.mpr rn).gcd_mul_left_cancel_right L] using shape n
      obtain ⟨D, rfl⟩ := rl
      have dp : 0 < D := Nat.pos_of_mul_pos_left lp
      have do' := odd.of_dvd_nat (dvd_mul_left D r)
      have lowerlevel : D = (M/r)*a := by
        apply Nat.eq_of_mul_eq_mul_left pr.pos
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' rm, hL]
      exact eta_pattern_of_lower dp do' ro ra e te aux ε off (ih (M/r) lt a D lowerlevel dp do')
    · have al : a ∣ L := hL ▸ dvd_mul_left .. 
      have full (p : ℕ) (pr : p.Prime) (pd : p ∣ L) : p^2 ∣ L ∧ Depleted p e := by
        have pa : p ∣ a := by_contra fun h ↦ newPrime ⟨p, pr, pd, h⟩
        have data := aux p pr pa
        exact ⟨data.2.1.trans al, data.2.2⟩
      obtain ⟨f, c, inside, w, rfl⟩ := te
      apply twisted_depleted_induction_base lp odd (fun p pr pd ↦ (full p pr pd).1) f inside c w
      intro p pr pd
      funext n
      rcases n.eq_zero_or_pos with rfl | hn
      · have hz : (rationalFourierPattern 2 L f + twistPattern L c) 0 = 0 := rfl
        simp only [patternU, Nat.zero_mul, hz, dvd_zero, if_true, mul_zero, add_zero, Pi.zero_apply]
      · exact (full p pr pd).2 n hn

/-- The paper's ordinary odd-level assertion, with no auxiliary primes or additional
geometric hypotheses, on all the indices of the actual rational Fourier pattern. -/
theorem odd_twisted_pattern_realized {N : ℕ} (np : 0 < N) (odd : Odd N) (f : Functions N)
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    ∃ a : ℕ → ℤ, (∑ d ∈ N.divisors, a d) = 0 ∧ twistPattern N a = rationalFourierPattern 2 N f + twistPattern N c :=
  eta_pattern_of_auxiliary N 1 N (Nat.mul_one N).symm np odd _ ⟨f, c, inside, w, rfl⟩
    (fun _ pr pd ↦ (pr.not_dvd_one pd).elim)

end OggCES.J0.DyadicCharacter

