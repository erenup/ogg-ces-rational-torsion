import OggCES.CubicSupportedNormInert

/-! # Cubic modular-unit factorization at levels 3pᵏ for inert p -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits UpstreamModular

private theorem depleted_single_three {p N : ℕ} (prime : p.Prime) (res : (p : ZMod 3) = -1)
    (k : ℕ) (np : 0 < N) (shape : N = 3*p^k) (square : p^2 ∣ p^k)
    (lower : OggCES.UnitFactorization (openDivisor (N := p^k) (pow_ne_zero _ prime.ne_zero)) 3)
    (f : Functions N) (allowed : Allowed (openDivisor np.ne') 3 f)
    (dep : patternU p (rationalFourierPattern 3 N f) = 0) : Splits (openDivisor np.ne') 3 f := by
  subst N
  let e := rationalFourierPattern 3 (3*p^k) f
  have ne : p ≠ 3 := by rintro rfl; exact (by decide : ((3 : ℕ) : ZMod 3) ≠ -1) res
  have nt : ¬3 ∣ p^k := fun d => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
    (Nat.prime_three.dvd_of_dvd_pow d)).symm
  have coeff (n : ℕ) (free : ¬3 ∣ n) : e n = if p^2 ∣ n then 0 else e 1 := by
    apply depleted_inert_coefficient prime res (e := e) rfl dep n
    intro b bp dn unit
    apply cubic_coefficient_coprime np f allowed bp
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr (fun d => free (d.trans dn))).symm,
       (prime.coprime_iff_not_dvd.mpr unit).symm.pow_right k⟩
  have pair : pairPattern 1 (p^2) ∈ realized np := by
    have rt : ((p^2 : ℕ) : ZMod 3) = 1 := by rw [Nat.cast_pow, res]; norm_num
    simpa only [one_mul] using pair_mem (d := 1) (t := p^2) np one_pos (pow_pos prime.pos _) rt
      (by simpa only [one_mul] using square.trans (dvd_mul_left (p^k) 3))
  obtain ⟨u, unit, pat⟩ := (realized np).nsmul_mem pair (e 1/8).val
  change openDivisor np.ne' u = 0 at unit
  change rationalFourierPattern 3 (3*p^k) u = (e 1/8).val • pairPattern 1 (p^2) at pat
  have allowed' : Allowed (openDivisor np.ne') 3 (f-u) := by
    obtain ⟨D, hd⟩ := allowed
    exact ⟨D, by rw [map_sub, unit, sub_zero, hd]⟩
  have cop : (ParabolicNorm.indexAt (p^k) 3).Coprime 3 := by
    rw [ParabolicNorm.indexAt, if_neg nt]; decide
  have rem := splits_supported_of_coprime_index Nat.prime_three (pow_pos prime.pos _) cop lower (f-u) allowed' (by
    intro n _ free
    rw [map_sub, Pi.sub_apply, pat]
    change e n - (e 1 / 8).val • pairPattern 1 (p^2) n = 0
    rw [coeff n free, nsmul_eq_mul, ZMod.natCast_zmod_val]
    by_cases d : p^2 ∣ n <;> simp [d, pairPattern, indicator, show (8 : ZMod 3) ≠ 0 by decide])
  simpa only [sub_add_cancel] using splits_add rem (splits_unit unit)

/-- At levels 3pᵏ, the two bottom levels p and 3p suffice for every exponent. -/
theorem cubic_single_three_inert_powers {p : ℕ} (prime : p.Prime) (res : (p : ZMod 3) = -1)
    (atP : OggCES.UnitFactorization (openDivisor prime.ne_zero) 3)
    (atThreeP : OggCES.UnitFactorization (openDivisor (N := 3*p) (Nat.mul_pos (by decide) prime.pos).ne') 3) (b : ℕ) :
    OggCES.UnitFactorization (openDivisor (N := 3*p^b) (Nat.mul_pos (by decide) (pow_pos prime.pos _)).ne') 3 := by
  have nonres : ((3 : ℕ) : ZMod 3) ≠ -1 := by decide
  have away : p ≠ 3 := fun h => nonres (h ▸ res)
  let : Fact p.Prime := ⟨prime⟩
  suffices lift : ∀ {N : ℕ} (np : 0 < N), N = 3*p^b → OggCES.UnitFactorization (openDivisor np.ne') 3 by
    exact lift (Nat.mul_pos (by decide) (pow_pos prime.pos _)) rfl
  induction b with
  | zero =>
    intro N np eq
    obtain rfl : N = 3 := by simpa using eq
    exact unit_factorization_genus_zero (N := 3) (by decide) 3
  | succ b ih =>
    intro N np eq
    cases b with
    | zero =>
      obtain rfl : N = 3*p := by simpa using eq
      exact atThreeP
    | succ k =>
      let M := 3*p^(k+1)
      have mp : 0 < M := Nat.mul_pos (by decide) (pow_pos prime.pos _)
      have div : p ∣ p^(k+1) := dvd_pow_self p (Nat.succ_ne_zero k)
      have lev : 3*p^(k+1+1) = p*M := by dsimp [M]; rw [pow_succ' p (k+1)]; ring
      have high := eq.trans lev
      clear eq
      subst N
      apply factorization_of_square_depletion (r := p) mp (div.trans (dvd_mul_left _ 3)) away (ih mp rfl)
      apply depleted_single_three prime res _ (Nat.mul_pos prime.pos mp) lev.symm
        (by rw [pow_succ' p (k+1), pow_two]; exact Nat.mul_dvd_mul_left p div)
      exact cubic_inert_prime_powers prime res atP _

end OggCES.J0.CubicDescent
