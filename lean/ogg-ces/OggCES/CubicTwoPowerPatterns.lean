import OggCES.TernaryPatternBaseCases

/-! # Cubic Euler patterns depleted at two on levels that are powers of two -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor PadicDisc LargePrime TernaryUnits

/-- The cubic Hecke relation fixes the Euler coefficient on indices prime to the level. -/
theorem cubic_coefficient_coprime {N : ℕ} (np : 0 < N) (f : Functions N)
    (allowed : Allowed (openDivisor np.ne') 3 f) {n : ℕ} (hn : 0 < n) (cop : n.Coprime N) :
    rationalFourierPattern 3 N f n = rationalFourierPattern 3 N f 1 := by
  let _ : NeZero N := ⟨np.ne'⟩
  let e := rationalFourierPattern 3 N f
  apply (gcd_of_depleted_factors e (L := N) hn (UpstreamModular.gammaZero_hecke_relation _ 3 f allowed) ?_).trans
    (congrArg e cop.gcd_eq_one)
  exact fun q hq qn qL ↦ (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qn qL cop).elim

/-- If the odd divisors of n have the coefficient at one, U₂ depletion determines
the coefficient at n: it vanishes when four divides n and equals e(1) otherwise. -/
theorem depleted_two_coefficient {e : ℕ → ZMod 3} (at_zero : e 0 = 0) (dep : patternU 2 e = 0)
    (n : ℕ) (odd : ∀ b > 0, b ∣ n → ¬2 ∣ b → e b = e 1) : e n = if 4 ∣ n then 0 else e 1 := by
  by_cases four : 4 ∣ n
  · rw [if_pos four]
    cases n with
    | zero => exact at_zero
    | succ n => exact square_zero Nat.prime_two (by decide : 2 ≠ 3) (fun n _ ↦ congrFun dep n) (Nat.succ_pos n) four
  rw [if_neg four]
  have hn : 0 < n := Nat.pos_of_ne_zero (fun z ↦ four (z ▸ dvd_zero 4))
  by_cases two : 2 ∣ n
  · obtain ⟨b, rfl⟩ := two
    have nb : ¬2 ∣ b := fun hb ↦ four (Nat.mul_dvd_mul_left 2 hb)
    have eqn := congrFun dep b
    change (2 : ZMod 3)*e (b*2) + (if 2 ∣ b then 0 else e b) = 0 at eqn
    rw [if_neg nb, odd b (Nat.pos_of_mul_pos_left hn) (dvd_mul_left b 2) nb,
      show (2 : ZMod 3) = -1 by decide, neg_one_mul] at eqn
    rw [Nat.mul_comm 2 b]
    linear_combination -eqn
  · exact odd n hn dvd_rfl two

/-- The indicated power of the (1,4) eta-pair pattern takes the value c off
the multiples of four and zero on the multiples of four. -/
theorem scaled_pair_four (c : ZMod 3) (n : ℕ) :
    ((c/8).val • pairPattern 1 4) n = if 4 ∣ n then 0 else c := by
  change (c/8).val • pairPattern 1 4 n = _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  by_cases dv : 4 ∣ n <;> simp [pairPattern, indicator, dv, show (8 : ZMod 3) ≠ 0 by decide]

/-- At a power-of-two level divisible by four, every U₂-depleted cubic pattern
is realized by a power of the rational modular unit (η(z)/η(4z))⁸. -/
theorem realized_two_power_depleted (k : ℕ) (four : 4 ∣ 2^k) (f : Functions (2^k))
    (allowed : Allowed (openDivisor (N := 2^k) (by positivity)) 3 f)
    (dep : patternU 2 (rationalFourierPattern 3 (2^k) f) = 0) :
    rationalFourierPattern 3 (2^k) f ∈ realized (N := 2^k) (by positivity) := by
  let np : 0 < 2^k := pow_pos (by decide) _
  let e := rationalFourierPattern 3 (2^k) f
  let a := (e 1/8).val
  have mem : pairPattern 1 4 ∈ realized np := by
    apply pair_mem (d := 1) (t := 4) np (by decide) (by decide) (by decide)
    exact four
  have eqn : a • pairPattern 1 4 = e := by
    funext n
    exact (scaled_pair_four (e 1) n).trans (depleted_two_coefficient (e := e) rfl dep n (fun b hb _ nt ↦
      cubic_coefficient_coprime np f allowed hb ((Nat.prime_two.coprime_iff_not_dvd.mpr nt).symm.pow_right k))).symm
  change e ∈ realized np
  rw [← eqn]
  exact (realized np).nsmul_mem mem a

end OggCES.J0.CubicDescent

