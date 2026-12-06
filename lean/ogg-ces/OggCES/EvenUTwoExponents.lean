import OggCES.EvenEtaProductHalf
import OggCES.EvenTwistedDescent

/-! # Exponents of `U₂` applied to a weight-zero eta cube

For a weight-zero eta cube with exponents `3c` on the divisors of `2M`, `M` even, the
half-period product is the eta cube with exponents `3·lowerTwist c` on the divisors
of `M`. These exponents again have weight zero, and their binary pattern is
`U₂` of the original pattern. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open OggCES.J0.EtaHalfShift

/-- Exponents of the eta cube of level `M` produced by `U₂`. -/
def lowerTwist (c : ℕ → ℤ) (d : ℕ) : ℤ :=
  (if Odd d then 3 * c d else 0) + -(if d % 4 = 2 then c (d/2) else 0) + 2 * c (2*d)

theorem lowerExponent_three (c : ℕ → ℤ) (d : ℕ) :
    lowerExponent (fun d ↦ 3 * c d) d = 3 * lowerTwist c d := by
  unfold lowerExponent lowerTwist
  split_ifs <;> ring

theorem sum_two_mod_four {M : ℕ} (mp : 0 < M) (two : 2 ∣ M) (F : ℕ → ℤ) :
    ∑ d ∈ M.divisors.filter (fun d ↦ d % 4 = 2), F d =
      ∑ δ ∈ (2*M).divisors.filter (fun d ↦ Odd d), F (2*δ) := by
  have := congrArg Multiplicative.toAdd
    (prod_two_mod_four (β := Multiplicative ℤ) mp two (fun d ↦ Multiplicative.ofAdd (F d)))
  simpa [toAdd_prod] using this

theorem sum_even_divisors {M : ℕ} (mp : 0 < M) (F : ℕ → ℤ) :
    ∑ d ∈ M.divisors, F (2*d) = ∑ δ ∈ (2*M).divisors.filter (fun d ↦ ¬Odd d), F δ := by
  have := congrArg Multiplicative.toAdd
    (prod_even_divisors (β := Multiplicative ℤ) mp (fun d ↦ Multiplicative.ofAdd (F d)))
  simpa [toAdd_prod] using this

/-- The three parts of a sum of `lowerTwist` over the divisors of an even number. -/
theorem sum_lowerTwist {g : ℕ} (gp : 0 < g) (two : 2 ∣ g) (c : ℕ → ℤ) :
    ∑ d ∈ g.divisors, lowerTwist c d =
      3 * (∑ δ ∈ (2*g).divisors.filter (fun d ↦ Odd d), c δ) -
        (∑ δ ∈ (2*g).divisors.filter (fun d ↦ Odd d), c δ) +
          2 * (∑ δ ∈ (2*g).divisors.filter (fun d ↦ ¬Odd d), c δ) := by
  unfold lowerTwist
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, ← Finset.sum_filter, sum_two_mod_four gp two, sum_even_divisors gp c,
    ← Finset.mul_sum, filter_odd_divisors gp]
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  ring

theorem lowerTwist_weight {M : ℕ} (mp : 0 < M) (two : 2 ∣ M) {c : ℕ → ℤ}
    (w : ∑ d ∈ (2*M).divisors, c d = 0) : ∑ d ∈ M.divisors, lowerTwist c d = 0 := by
  rw [sum_lowerTwist mp two]
  have split := Finset.sum_filter_add_sum_filter_not (2*M).divisors (fun d ↦ Odd d) c
  rw [w] at split
  linear_combination 2 * split

theorem lowerTwist_pattern {M : ℕ} (mp : 0 < M) (two : 2 ∣ M) {c : ℕ → ℤ}
    (w : ∑ d ∈ (2*M).divisors, c d = 0) :
    twistPattern M (lowerTwist c) = patternU 2 (twistPattern (2*M) c) := by
  funext n
  rw [twistPattern_gcd mp _ (lowerTwist_weight mp two w), patternU,
    twistPattern_gcd (by omega) c w, twistPattern_gcd (by omega) c w]
  have h2 : ((2:ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | hn
  · -- `n` even: the sum is even
    have dn : 2 ∣ n := ⟨k, by omega⟩
    rw [if_pos dn]
    have gp : 0 < n.gcd M := Nat.gcd_pos_of_pos_right n mp
    rw [sum_lowerTwist gp (Nat.dvd_gcd dn two)]
    push_cast
    rw [show (3:ZMod 2) = 1 by decide, show (2:ZMod 2) = 0 by decide]
    ring
  · -- `n` odd: only odd divisors occur
    have nd : ¬2 ∣ n := fun h ↦ (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h)
    rw [if_neg nd]
    have g1 : n.gcd M = n.gcd (2*M) := by
      rw [Nat.Coprime.gcd_mul_left_cancel_right]
      exact (Nat.coprime_two_right.mpr hn).symm
    rw [g1]
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    have dodd : Odd d := hn.of_dvd_nat ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left _ _))
    have d4 : ¬ d % 4 = 2 := by obtain ⟨k, rfl⟩ := dodd; omega
    unfold lowerTwist
    rw [if_pos dodd, if_neg d4]
    push_cast
    rw [show (3:ZMod 2) = 1 by decide, show (2:ZMod 2) = 0 by decide]
    ring

end OggCES.J0.DyadicCharacter
