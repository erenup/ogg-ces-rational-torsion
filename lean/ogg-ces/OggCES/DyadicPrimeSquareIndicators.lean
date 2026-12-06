import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Binary inclusion-exclusion for products of distinct prime squares -/

namespace OggCES.J0.DyadicCharacter
open scoped BigOperators

/-- The square of a product of distinct primes divides an integer exactly
when the square of each of those primes divides it. -/
theorem prime_product_sq_dvd_iff {T : Finset ℕ} (prime : ∀ p ∈ T, p.Prime) (n : ℕ) :
    (∏ p ∈ T, p) ^ 2 ∣ n ↔ ∀ p ∈ T, p ^ 2 ∣ n := by
  rw [← Finset.prod_pow]
  constructor
  · intro d p hp
    exact (Finset.dvd_prod_of_mem (fun q ↦ q ^ 2) hp).trans d
  · apply Finset.prod_dvd_of_isRelPrime
    intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne).pow 2 2)

/-- The sum of the patterns of the eta quotients indexed by all subproducts
is the indicator that no prime square from a nonempty set divides the index. -/
theorem binary_prime_square_inclusion_exclusion {S : Finset ℕ} (nonempty : S.Nonempty)
    (prime : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (∑ T ∈ S.powerset, if (∏ p ∈ T, p) ^ 2 ∣ n then (0 : ZMod 2) else 1) =
      if ∀ p ∈ S, ¬ p ^ 2 ∣ n then 1 else 0 := by
  classical
  let A := S.filter (fun p ↦ p ^ 2 ∣ n)
  have indicator (T : Finset ℕ) (ht : T ∈ S.powerset) : ((∏ p ∈ T, p) ^ 2 ∣ n) ↔ T ⊆ A := by
    rw [prime_product_sq_dvd_iff (fun p hp ↦ prime p (Finset.mem_powerset.mp ht hp))]
    exact ⟨fun h p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp ht hp, h p hp⟩,
      fun h p hp ↦ (Finset.mem_filter.mp (h hp)).2⟩
  have filtered : S.powerset.filter (fun T ↦ T ⊆ A) = A.powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h ↦ ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
  have count : (∑ T ∈ S.powerset, if T ⊆ A then (1 : ZMod 2) else 0) = (A.powerset.card : ZMod 2) := by
    rw [← Finset.sum_filter, filtered]
    simp
  have rewriteSum : (∑ T ∈ S.powerset, if (∏ p ∈ T, p) ^ 2 ∣ n then (0 : ZMod 2) else 1) =
      ∑ T ∈ S.powerset, (1 - if T ⊆ A then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro T ht
    rw [if_congr (indicator T ht) rfl rfl]
    split <;> simp
  rw [rewriteSum, Finset.sum_sub_distrib, count]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset, Nat.cast_pow,
    Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_pow nonempty.card_pos.ne', zero_sub, ZMod.neg_eq_self_mod_two]
  by_cases none : ∀ p ∈ S, ¬p ^ 2 ∣ n
  · have empty : A = ∅ := Finset.filter_eq_empty_iff.mpr none
    simpa [empty] using none
  · have pos : 0 < A.card := Finset.card_pos.mpr (by
      push Not at none
      obtain ⟨p, hp, d⟩ := none
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, d⟩⟩)
    simp [none, zero_pow pos.ne']

end OggCES.J0.DyadicCharacter

