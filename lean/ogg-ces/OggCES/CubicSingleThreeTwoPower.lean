import OggCES.CubicTwoPowerPrimary
import OggCES.CubicNormPatternDescent

/-! # Cubic unit factorization on X₀(3·2ᵏ) -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits UpstreamModular ModularCurve

/-- On an even level 3M with 3 ∤ M, an Euler pattern supported on multiples of three
is realized by pulling a modular unit up from M whenever cubic factorization holds there. -/
theorem splits_supported_single_three {M : ℕ} (mp : 0 < M) (even : 2 ∣ M) (nt : ¬3 ∣ M)
    (lower : OggCES.UnitFactorization (openDivisor mp.ne') 3) (g : Functions (3*M))
    (allowed : Allowed (openDivisor (Nat.mul_pos (by decide : 0 < 3) mp).ne') 3 g)
    (sup : ∀ n > 0, ¬3 ∣ n → rationalFourierPattern 3 (3*M) g n = 0) :
    Splits (openDivisor (Nat.mul_pos (by decide : 0 < 3) mp).ne') 3 g := by
  let prime : Nat.Prime 3 := by decide
  let np := Nat.mul_pos prime.pos mp
  let δ := (Units.map (degeneracy prime.ne_zero (dvd_refl (3*M))).toMonoidHom).toAdditive
  have cop : (ParabolicNorm.indexAt M 3).Coprime 3 := by rw [ParabolicNorm.indexAt, if_neg nt]; decide
  obtain ⟨v, ⟨D, dv⟩, ev, _⟩ := ParabolicNorm.descend_cubic_pattern mp prime cop g allowed sup
  obtain ⟨u, h, du, fac⟩ := lower v D dv
  have pu (n : ℕ) : rationalFourierPattern 3 M v n = rationalFourierPattern 3 M u n := by
    rw [fac, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
      show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul, add_zero]
  apply splits_even_of_realized np (even.trans (dvd_mul_left M 3)) g allowed
  refine ⟨δ u, ?_, funext fun n ↦ ?_⟩
  · change openDivisor np.ne' ((Units.map (degeneracy prime.ne_zero (dvd_refl (3*M))).toMonoidHom).toAdditive u) = 0
    rw [Degeneracy.pull_principal mp.ne' np.ne', du, map_zero]
  · change rationalFourierPattern 3 (3*M) (δ u) n = _
    rw [pattern_of_dilation 3 prime.ne_zero (dvd_refl (3*M)) u (δ u) rfl n, patternB]
    by_cases d : 3 ∣ n
    · rw [if_pos d, ← pu, ev, Nat.div_mul_cancel d]
    · rw [if_neg d]
      exact (sup n (Nat.pos_of_ne_zero (fun e ↦ d (e ▸ dvd_zero 3))) d).symm

private theorem splits_depleted {N : ℕ} (np : 0 < N) (k : ℕ) (shape : N = 3*2^k) (sq : 4 ∣ 2^k)
    (f : Functions N) (allowed : Allowed (openDivisor np.ne') 3 f)
    (dep : patternU 2 (rationalFourierPattern 3 N f) = 0) : Splits (openDivisor np.ne') 3 f := by
  subst N
  let e := rationalFourierPattern 3 (3*2^k) f
  let mp := pow_pos (by decide : 0 < 2) k
  have even : 2 ∣ 2^k := (by decide : 2 ∣ 4).trans sq
  have nt : ¬3 ∣ 2^k := fun dv ↦ (by decide : ¬3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow dv)
  have shape (n : ℕ) (no : ¬3 ∣ n) : e n = if 4 ∣ n then 0 else e 1 := by
    apply depleted_two_coefficient (e := e) rfl dep n
    intro b hb dn odd
    apply cubic_coefficient_coprime np f allowed hb
    exact Nat.coprime_mul_iff_right.mpr
      ⟨((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (fun dv ↦ no (dv.trans dn))).symm,
       (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm.pow_right k⟩
  have pair : pairPattern 1 4 ∈ realized np := pair_mem (d := 1) (t := 4) np (by decide) (by decide) (by decide)
    (sq.trans (dvd_mul_left (2^k) 3))
  obtain ⟨u, du, up⟩ := (realized np).nsmul_mem pair (e 1/8).val
  change openDivisor np.ne' u = 0 at du
  change rationalFourierPattern 3 (3*2^k) u = (e 1/8).val • pairPattern 1 4 at up
  have ag : Allowed (openDivisor np.ne') 3 (f-u) := by
    obtain ⟨D, hd⟩ := allowed
    exact ⟨D, by rw [map_sub, du, sub_zero, hd]⟩
  have sg := splits_supported_single_three mp even nt (cubic_factorization_two_power k) (f-u) ag (by
    intro n _ no
    rw [map_sub, Pi.sub_apply, up, scaled_pair_four]
    exact sub_eq_zero.mpr (shape n no))
  simpa only [sub_add_cancel] using splits_add sg (splits_unit du)

private theorem factor_at (k : ℕ) {N : ℕ} (np : 0 < N) (shape : N = 3*2^k) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  induction k generalizing N with
  | zero =>
    obtain rfl : N = 3 := by simpa using shape
    exact unit_factorization_genus_zero (N := 3) (by decide) 3
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      obtain rfl : N = 6 := by simpa using shape
      exact unit_factorization_genus_zero (N := 6) (by decide) 3
    let M := 3*2^k
    have mp : 0 < M := Nat.mul_pos (by decide) (pow_pos (by decide) _)
    have two : 2 ∣ M := (dvd_pow_self 2 zero).trans (dvd_mul_left (2^k) 3)
    have lev : 3*2^(k+1) = 2*M := by dsimp only [M]; rw [pow_succ']; ring
    have change_level := shape.trans lev
    clear shape
    subst N
    apply factorization_of_square_depletion (r := 2) mp two (by decide) (ih mp rfl)
    exact splits_depleted (Nat.mul_pos Nat.prime_two.pos mp) (k+1) lev.symm
      (by rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 (dvd_pow_self 2 zero))

/-- The cubic unit factorization holds at every level with a single factor of three
and all other prime factors equal to two. -/
theorem cubic_factorization_three_two_power (k : ℕ) :
    OggCES.UnitFactorization (openDivisor (N := 3*2^k) (by positivity)) 3 :=
  factor_at k (by positivity) rfl

end OggCES.J0.CubicDescent

