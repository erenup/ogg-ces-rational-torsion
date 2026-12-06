import OggCES.J0
import Mathlib.Data.Nat.Factorization.Basic

/-! # Divisor sums for the ternary eta units in Lemma E3 -/

namespace OggCES.J0.TernaryUnits

def indicator (d n : ℕ) : ZMod 3 := if d ∣ n then 1 else 0
def pairPattern (d e : ℕ) (n : ℕ) : ZMod 3 := 8*(indicator d n - indicator e n)

/-- Integer Möbius coefficients with the factor eight built into the divisor sum. -/
theorem mobius_eight (ε : ℕ → ZMod 3) :
    ∃ a : ℕ → ℤ, ∀ n, 0<n → (8:ZMod 3)*(∑ d ∈ n.divisors, (a d:ZMod 3)) = ε n := by
  let lift (n : ℕ) : ℤ := ((ε n / 8).val : ℤ)
  let a (n : ℕ) : ℤ := ∑ ab ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius ab.1 * lift ab.2
  have eqn : ∀ n, 0<n → ∑ d ∈ n.divisors, a d = lift n :=
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr (fun _ _ ↦ rfl)
  refine ⟨a,fun n hn ↦ ?_⟩
  rw [← Int.cast_sum,eqn n hn]
  simp only [lift,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact (mul_comm _ _).trans (div_mul_cancel₀ _ (by decide : (8:ZMod 3) ≠ 0))

theorem sum_indicators {D : ℕ} (pos : 0 < D) (a : ℕ → ℤ) (n : ℕ) :
    ∑ d ∈ D.divisors, (a d:ZMod 3)*indicator d n =
      ∑ d ∈ (n.gcd D).divisors, (a d:ZMod 3) := by
  rw [← commonDivisors D n pos,Finset.sum_filter]
  simp [indicator,mul_ite]

/-- Every divisor of a product of primes congruent to 1 modulo 3 has
the same residue. Arbitrarily high powers of the primes are allowed. -/
def GoodFactors (D : ℕ) : Prop := ∀ p, p.Prime → p ∣ D → (p : ZMod 3) = 1

theorem residue_one_of_good {D t : ℕ} (pos : 0 < D) (good : GoodFactors D) (ht : t ∣ D) :
    (t : ZMod 3) = 1 := by
  induction t using Nat.recOnMul with
  | zero => simp at ht; omega
  | one => simp
  | prime p hp => exact good p hp ht
  | mul a b ia ib =>
    rw [Nat.cast_mul,ia ((dvd_mul_right a b).trans ht),ib ((dvd_mul_left b a).trans ht),one_mul]

theorem good_coprime_three {D : ℕ} (good : GoodFactors D) : Nat.Coprime 3 D := by
  apply (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
  intro hd
  exact (by decide : (3:ZMod 3) ≠ 1) (good 3 (by decide) hd)

private theorem sum_pairs (D : ℕ) (a : ℕ → ℤ) (d e : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ D.divisors, (a k:ZMod 3)*pairPattern (d k) (e k) n) =
      8*((∑ k ∈ D.divisors, (a k:ZMod 3)*indicator (d k) n) -
        ∑ k ∈ D.divisors, (a k:ZMod 3)*indicator (e k) n) := by
  simp only [pairPattern,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A difference with the top divisor realizes any divisor pattern
vanishing at the top; rescaling the pair restricts it to multiples of s. -/
theorem block_coefficients {D s : ℕ} (pos : 0 < D) (sp : 0 < s) (ε : ℕ → ZMod 3) (top : ε D = 0) :
    ∃ a : ℕ → ℤ, ∀ n, (∑ d ∈ D.divisors, (a d:ZMod 3)*pairPattern (s*d) (s*D) n) =
      if s ∣ n then ε ((n/s).gcd D) else 0 := by
  obtain ⟨a,ha⟩ := mobius_eight ε
  have tot := (ha D pos).trans top
  refine ⟨a,fun n ↦ ?_⟩
  rw [sum_pairs D a (s*·) (fun _ ↦ s*D),← Finset.sum_mul,mul_sub,← mul_assoc,tot,zero_mul,sub_zero]
  by_cases ds : s ∣ n
  · obtain ⟨k,rfl⟩ := ds
    have eqn (d : ℕ) : indicator (s*d) (s*k) = indicator d k := by
      simp only [indicator,Nat.mul_dvd_mul_iff_left sp]
    simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ sp,eqn,sum_indicators pos]
    exact ha _ (Nat.gcd_pos_of_pos_right _ pos)
  · rw [if_neg ds]
    have off (d : ℕ) : indicator (s*d) n = 0 := if_neg (fun h ↦ ds ((dvd_mul_right s d).trans h))
    simp [off]

/-- Subtracting the same exponent at rd removes all coefficients with
r dividing the Fourier index, for an arbitrary level prime to r. -/
theorem away_coefficients {D r : ℕ} (pos : 0 < D) (cop : r.Coprime D) (ε : ℕ → ZMod 3) :
    ∃ a : ℕ → ℤ, ∀ n, (∑ d ∈ D.divisors, (a d:ZMod 3)*pairPattern d (d*r) n) =
      if r ∣ n then 0 else ε (n.gcd D) := by
  obtain ⟨a,ha⟩ := mobius_eight ε
  refine ⟨a,fun n ↦ ?_⟩
  by_cases hr : r ∣ n
  · rw [if_pos hr]
    apply Finset.sum_eq_zero
    intro d hd
    have eqn : d*r ∣ n ↔ d ∣ n := ⟨fun h ↦ (dvd_mul_right _ _).trans h,
      fun h ↦ (cop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)).symm.mul_dvd_of_dvd_of_dvd h hr⟩
    simp [pairPattern,indicator,eqn]
  · rw [if_neg hr,sum_pairs D a (fun d ↦ d) (·*r) n]
    have off (d : ℕ) : indicator (d*r) n = 0 := if_neg (fun h ↦ hr ((dvd_mul_left r d).trans h))
    simpa [off,sum_indicators pos] using ha (n.gcd D) (Nat.gcd_pos_of_pos_right _ pos)

end OggCES.J0.TernaryUnits
