import OggCES.DyadicOddLevelKernel
import OggCES.DyadicPrimeSquareIndicators
import OggCES.DyadicFullyDepletedPattern
import OggCES.GenusZeroUnitFactorization

/-! # Realizing fully depleted binary patterns by rational eta units -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IntegralFourier FourierDivisor LargePrime PadicDisc UpstreamModular ModularCurve
open scoped BigOperators Classical

/-- The indicator that no square from a finite nonempty set of odd prime
divisors divides the index is realized by a rational modular unit whenever
all those squares divide the level. -/
theorem binary_prime_square_indicator_unit {N : ℕ} (np : 0 < N) (odd : Odd N)
    (S : Finset ℕ) (nonempty : S.Nonempty) (prime : ∀ p ∈ S, p.Prime) (level : ∀ p ∈ S, p ^ 2 ∣ N) :
    ∃ u : Functions N, openDivisor np.ne' u = 0 ∧
      ∀ n, rationalFourierPattern 2 N u n = if ∀ p ∈ S, ¬ p ^ 2 ∣ n then 1 else 0 := by
  classical
  have term (T : Finset ℕ) : ∃ v : Functions N, openDivisor np.ne' v = 0 ∧
      (T ⊆ S → ∀ n, rationalFourierPattern 2 N v n = if (∏ p ∈ T, p) ^ 2 ∣ n then 0 else 1) := by
    by_cases sub : T ⊆ S
    · let a := ∏ p ∈ T, p
      have dv : a ^ 2 ∣ N := (prime_product_sq_dvd_iff (fun p hp ↦ prime p (sub hp)) N).mpr
        (fun p hp ↦ level p (sub hp))
      have oa : Odd a := odd.of_dvd_nat ((dvd_pow_self a (by decide : 2 ≠ 0)).trans dv)
      obtain ⟨u, _, du, pat⟩ := odd_square_eta_cube_unit np oa dv
      exact ⟨u, du, fun _ ↦ pat⟩
    · exact ⟨0, map_zero _, fun h ↦ (sub h).elim⟩
  choose v dv pv using term
  refine ⟨∑ T ∈ S.powerset, v T, by simp only [map_sum, dv, Finset.sum_const_zero], ?_⟩
  intro n
  rw [map_sum, Finset.sum_apply]
  exact (Finset.sum_congr rfl (fun T hT ↦ pv T (Finset.mem_powerset.mp hT) n)).trans
    (binary_prime_square_inclusion_exclusion nonempty prime n)

private theorem binary_at_zero {N : ℕ} (u : Functions N) : rationalFourierPattern 2 N u 0 = 0 := rfl

/-- The rational-function case of the fully depleted base of the odd-level
induction. Every prime dividing the level occurs at least twice, and the
function's binary Euler pattern is depleted at each of these primes. -/
theorem dyadic_fully_depleted_splits {N : ℕ} (np : 0 < N) (odd : Odd N)
    (squares : ∀ p : ℕ, p.Prime → p ∣ N → p ^ 2 ∣ N) (f : Functions N)
    (div : Allowed (openDivisor np.ne') 2 f)
    (dep : ∀ p : ℕ, p.Prime → p ∣ N → patternU p (rationalFourierPattern 2 N f) = 0) :
    Splits (openDivisor np.ne') 2 f := by
  classical
  by_cases one : N = 1
  · subst N
    obtain ⟨D, hD⟩ := div
    exact unit_factorization_genus_zero (by decide : 1 ∈ genusZeroLevels) 2 f D hD
  let S := N.primeFactors
  have mem (p : ℕ) : p ∈ S ↔ p.Prime ∧ p ∣ N := Nat.mem_primeFactors_of_ne_zero np.ne'
  obtain ⟨p, pp, pn⟩ := Nat.exists_prime_and_dvd one
  have nonempty : S.Nonempty := ⟨p, (mem p).mpr ⟨pp, pn⟩⟩
  obtain ⟨u, unit, pattern⟩ := binary_prime_square_indicator_unit np odd S nonempty
    (fun q hq ↦ ((mem q).mp hq).1) (fun q hq ↦ squares q ((mem q).mp hq).1 ((mem q).mp hq).2)
  let e := rationalFourierPattern 2 N f 1
  apply (odd_level_splits_iff_realized np odd f div).mpr
  refine ⟨e.val • u, by rw [map_nsmul, unit, nsmul_zero], ?_⟩
  funext n
  cases n with
  | zero => exact (binary_at_zero _).trans (binary_at_zero _).symm
  | succ n =>
    have pn := Nat.succ_pos n
    rw [map_nsmul, Pi.smul_apply, pattern, dyadic_fully_depleted_pattern np odd f div dep pn, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
    by_cases ex : ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q ^ 2 ∣ n + 1
    · have existsSquare := ex
      obtain ⟨q, hq, qN, qn⟩ := ex
      have no : ¬∀ a ∈ S, ¬a ^ 2 ∣ n + 1 := fun h ↦ h q ((mem q).mpr ⟨hq, qN⟩) qn
      rw [if_neg no, if_pos existsSquare, mul_zero]
    · have clear : ∀ a ∈ S, ¬a ^ 2 ∣ n + 1 := fun a ha d ↦ ex ⟨a, ((mem a).mp ha).1, ((mem a).mp ha).2, d⟩
      rw [if_neg ex, if_pos clear, mul_one]

end OggCES.J0.DyadicCharacter

