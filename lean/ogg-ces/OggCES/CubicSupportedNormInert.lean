import OggCES.CubicNormPatternDescent
import OggCES.CubicInertPrimePower

/-! # Cubic norm descent and Fourier coefficients at an inert prime -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits UpstreamModular ModularCurve

/-- A pattern supported on the multiples of r splits if the lower level splits
and the degree of the degeneracy map is prime to three. -/
theorem splits_supported_of_coprime_index {r M : ℕ} (prime : r.Prime) (mp : 0 < M)
    (cop : (ParabolicNorm.indexAt M r).Coprime 3)
    (lower : OggCES.UnitFactorization (openDivisor mp.ne') 3) (g : Functions (r*M))
    (allowed : Allowed (openDivisor (Nat.mul_pos prime.pos mp).ne') 3 g)
    (sup : ∀ n > 0, ¬r ∣ n → rationalFourierPattern 3 (r*M) g n = 0) :
    Splits (openDivisor (Nat.mul_pos prime.pos mp).ne') 3 g := by
  let np := Nat.mul_pos prime.pos mp
  let δ := (Units.map (degeneracy prime.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive
  obtain ⟨v, ⟨D, dv⟩, ev, _⟩ := ParabolicNorm.descend_cubic_pattern mp prime cop g allowed sup
  obtain ⟨u, h, du, fac⟩ := lower v D dv
  have pu (n : ℕ) : rationalFourierPattern 3 M v n = rationalFourierPattern 3 M u n := by
    rw [fac, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
      show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul, add_zero]
  apply (splits_iff_realized np g allowed).mpr
  refine ⟨δ u, ?_, funext fun n => ?_⟩
  · change openDivisor np.ne' ((Units.map (degeneracy prime.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive u) = 0
    rw [Degeneracy.pull_principal mp.ne' np.ne', du, map_zero]
  · change rationalFourierPattern 3 (r*M) (δ u) n = _
    rw [pattern_of_dilation 3 prime.ne_zero (dvd_refl (r*M)) u (δ u) rfl n, patternB]
    by_cases d : r ∣ n
    · rw [if_pos d, ← pu, ev, Nat.div_mul_cancel d]
    · rw [if_neg d]
      exact (sup n (Nat.pos_of_ne_zero (fun e => d (e ▸ dvd_zero r))) d).symm

/-- For p congruent to minus one modulo three, the Uₚ-depletion relation
determines the coefficient at n from the coefficients of its prime-to-p divisors. -/
theorem depleted_inert_coefficient {p : ℕ} (prime : p.Prime) (res : (p : ZMod 3) = -1)
    {e : ℕ → ZMod 3} (at_zero : e 0 = 0) (dep : patternU p e = 0) (n : ℕ)
    (away : ∀ b > 0, b ∣ n → ¬p ∣ b → e b = e 1) :
    e n = if p^2 ∣ n then 0 else e 1 := by
  have ne : p ≠ 3 := by rintro rfl; exact (by decide : ((3 : ℕ) : ZMod 3) ≠ -1) res
  by_cases sq : p^2 ∣ n
  · rw [if_pos sq]
    cases n with
    | zero => exact at_zero
    | succ n => exact square_zero prime ne (fun j _ => congrFun dep j) (Nat.succ_pos n) sq
  rw [if_neg sq]
  have pos : 0 < n := Nat.pos_of_ne_zero (fun h => sq (h ▸ dvd_zero _))
  by_cases div : p ∣ n
  · obtain ⟨b, rfl⟩ := div
    have unit : ¬p ∣ b := fun d => sq (by simpa only [pow_two] using Nat.mul_dvd_mul_left p d)
    have val := congrFun dep b
    change (p : ZMod 3) * e (b*p) + (if p ∣ b then 0 else e b) = 0 at val
    rw [if_neg unit, away b (Nat.pos_of_mul_pos_left pos) (dvd_mul_left b p) unit,
      res, neg_one_mul] at val
    rw [Nat.mul_comm]
    linear_combination -val
  · exact away n pos dvd_rfl div

end OggCES.J0.CubicDescent
