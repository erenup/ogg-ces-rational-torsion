import OggCES.DyadicPrimeSquareDepletion

/-! # Simultaneous depletion at every prime dividing an odd level -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IntegralFourier FourierDivisor PadicDisc LargePrime
open scoped Classical

/-- For an even open divisor at an odd level, simultaneous depletion at
every bad prime leaves a single coefficient. At positive indices the
pattern vanishes precisely on the union of the bad prime squares when the
first coefficient is nonzero. -/
theorem dyadic_fully_depleted_pattern {N : ℕ} (np : 0 < N) (odd : Odd N) (f : Functions N)
    (div : Allowed (openDivisor np.ne') 2 f)
    (dep : ∀ r : ℕ, r.Prime → r ∣ N → patternU r (rationalFourierPattern 2 N f) = 0)
    {n : ℕ} (hn : 0 < n) :
    rationalFourierPattern 2 N f n =
      if ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p ^ 2 ∣ n then 0 else rationalFourierPattern 2 N f 1 := by
  classical
  let e := rationalFourierPattern 2 N f
  have core (m : ℕ) : 0 < m → (¬∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p ^ 2 ∣ m) → e m = e 1 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro mp clear
      by_cases cop : m.Coprime N
      · exact dyadic_pattern_coprime np f div mp cop
      obtain ⟨p, pp, pm, pn⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
      obtain ⟨k, eqn⟩ := pm
      have kp : 0 < k := Nat.pos_of_mul_pos_left (eqn ▸ mp)
      have km : k < m := eqn ▸ (by nlinarith only [pp.one_lt, kp] : k < p * k)
      have free : ¬p ∣ k := fun h ↦ clear ⟨p, pp, pn, eqn ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left p h)⟩
      have sub : k ∣ m := eqn ▸ dvd_mul_left k p
      have ind := ih k km kp (fun ⟨q, qp, qn, qk⟩ ↦ clear ⟨q, qp, qn, qk.trans sub⟩)
      have po := odd.of_dvd_nat pn
      obtain ⟨j, hj⟩ := po
      have cast : (p : ZMod 2) = 1 := by rw [hj]; push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
      have coeff := congrFun (dep p pp pn) k
      change (p : ZMod 2) * e (k * p) + (if p ∣ k then 0 else e k) = 0 at coeff
      rw [cast, one_mul, if_neg free] at coeff
      have same : e (k * p) = e k := by simpa only [ZMod.neg_eq_self_mod_two] using eq_neg_of_add_eq_zero_left coeff
      rw [eqn, Nat.mul_comm p k, same, ind]
  split
  · rename_i existsP
    obtain ⟨p, pp, pn, sq⟩ := existsP
    have po := odd.of_dvd_nat pn
    have p2 : p ≠ 2 := by obtain ⟨k, hk⟩ := po; omega
    exact square_zero pp p2 (fun m _ ↦ congrFun (dep p pp pn) m) hn sq
  · exact core n hn ‹_›

end OggCES.J0.DyadicCharacter

