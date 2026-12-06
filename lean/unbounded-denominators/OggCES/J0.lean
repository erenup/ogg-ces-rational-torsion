module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic

/-!
# Eta exponents for the Γ₀(N) argument

The arithmetic assertion in Lemma E(a) of `paper/sec_l5.tex` is that at every
level and prime ℓ ≥ 5, every function of the gcd vanishing at the full level
can be realized by integral eta exponents satisfying Ligozat's conditions.
The exponents are constructed by Möbius inversion. The files `EtaCusps` and `EtaCoefficients`
construct the corresponding analytic function and establish its expansions.

The second part proves the sequence-theoretic deductions of the Hecke
relation (section `sec_hecke`) and the depletion corollary (section
`sec_patterns`), starting with the paper's explicit operators Bᵣ and Uᵣ.
-/

@[expose] public section

namespace OggCES.J0

open scoped BigOperators

/-- Conditions on the integer exponents in the paper's input (Lig). -/
structure LigozatConditions (M : ℕ) (r : ℕ → ℤ) : Prop where
  weight_zero : ∑ d ∈ M.divisors, r d = 0
  at_infinity : (24 : ℤ) ∣ ∑ d ∈ M.divisors, (d : ℤ) * r d
  at_zero : (24 : ℤ) ∣ ∑ d ∈ M.divisors, (↑(M / d) : ℤ) * r d
  square : IsSquare (∏ d ∈ M.divisors, (d : ℚ) ^ r d)

/-- Exponent of the factor `(1 − qⁿ)` in the Euler product for an eta quotient. -/
def etaExponent (M : ℕ) (r : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ M.divisors.filter (· ∣ n), r d

theorem commonDivisors (M n : ℕ) (hM : 0 < M) :
    M.divisors.filter (· ∣ n) = (n.gcd M).divisors := by
  ext d
  have hG : n.gcd M ≠ 0 := (Nat.gcd_pos_of_pos_right n hM).ne'
  simp [Nat.mem_divisors, hM.ne', hG, Nat.dvd_gcd_iff, and_comm]

/-- The arithmetic construction in Lemma E(a). Only the values of ε on the divisors
of M occur in the conclusion. All chosen exponents are multiples of 24. -/
theorem etaExponents_realize_gcd_pattern
    (M ℓ : ℕ) (hM : 0 < M) (hp : ℓ.Prime) (hℓ : 5 ≤ ℓ)
    (ε : ℕ → ZMod ℓ) (hε : ε M = 0) :
    ∃ r : ℕ → ℤ, LigozatConditions M r ∧ (∀ d, (24 : ℤ) ∣ r d) ∧
      ∀ n, ((etaExponent M r n : ℤ) : ZMod ℓ) = ε (n.gcd M) := by
  let _ : Fact ℓ.Prime := ⟨hp⟩
  have h24 : (24 : ZMod ℓ) ≠ 0 := by
    intro h
    have hd : ℓ ∣ 24 := (ZMod.natCast_eq_zero_iff 24 ℓ).1 h
    have ht : ¬ ℓ ∣ 2 := fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have hs : ¬ ℓ ∣ 3 := fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 3) hd
      omega
    change ℓ ∣ 2^3 * 3 at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ht (hp.dvd_of_dvd_pow h)
    · exact hs h
  let lift (n : ℕ) : ℤ := ((ε n / 24).val : ℤ)
  let coeff (n : ℕ) : ℤ :=
    ∑ ab ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius ab.1 * lift ab.2
  have hsum : ∀ n > 0, ∑ d ∈ n.divisors, coeff d = lift n :=
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr (fun _ _ => rfl)
  let r (d : ℕ) : ℤ := 24 * coeff d
  have hr (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, r d = 24 * lift n := by
    simp only [r, ← Finset.mul_sum, hsum n hn]
  have sumWeighted (w : ℕ → ℤ) : (24 : ℤ) ∣ ∑ d ∈ M.divisors, w d * r d := by
    refine ⟨∑ d ∈ M.divisors, w d * coeff d, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by dsimp [r]; ring
  refine ⟨r, ⟨?_, sumWeighted _, sumWeighted _, ?_⟩, fun d => ⟨coeff d, rfl⟩, ?_⟩
  · simp [hr M hM, lift, hε]
  · refine ⟨∏ d ∈ M.divisors, (d : ℚ) ^ (12 * coeff d), ?_⟩
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro d hd
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [← zpow_add₀ hd0]
    congr 1
    dsimp [r]
    ring
  · intro n
    rw [etaExponent, commonDivisors M n hM, hr _ (Nat.gcd_pos_of_pos_right n hM)]
    simp only [lift, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val]
    field_simp

section Patterns

variable {K : Type*} [Field K]

/-- The pattern operators Bᵣ and Uᵣ from the section on unit parts and patterns. -/
def patternB (r : ℕ) (e : ℕ → K) (n : ℕ) : K :=
  if r ∣ n then e (n / r) else 0

def patternU (r : ℕ) (e : ℕ → K) (n : ℕ) : K :=
  (r : K) * e (n * r) + if r ∣ n then 0 else e n

/-- Step (4) of the Hecke relation. The input is the coefficient equation for
the function and its diamond translate. Both the invertible and the
residue-characteristic cases follow from the same equation. -/
theorem hecke_recurrence (r : ℕ) (hr : 1 < r) (e diamond : ℕ → K)
    (hecke : ∀ n > 0, patternU r e n + patternB r diamond n =
      e n + (r : K) * diamond n) :
    ∀ n > 0, e (n * r) = diamond n := by
  have hrpos : 0 < r := by omega
  intro n
  by_cases hzero : (r : K) = 0
  · intro hn
    have eqn := hecke (n * r) (Nat.mul_pos hn hrpos)
    simpa [patternU, patternB, hzero, Nat.mul_div_cancel _ hrpos] using eqn.symm
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have eqn := hecke n hn
      apply mul_left_cancel₀ hzero
      by_cases hd : r ∣ n
      · have hquot : 0 < n / r := Nat.div_pos (Nat.le_of_dvd hn hd) hrpos
        have prev := ih (n / r) (Nat.div_lt_self hn hr) hquot
        rw [Nat.div_mul_cancel hd] at prev
        simp only [patternU, patternB, hd, ite_true, add_zero, ← prev] at eqn
        exact add_right_cancel (eqn.trans (add_comm _ _))
      · simpa [patternU, patternB, hd, add_comm (e n)] using eqn

/-- The product of the prime factors of n, with multiplicities, supported on N. -/
def levelPart (N n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (· ∣ N)).prod

/-- The Γ₀(N) conclusion of the Hecke coefficient recurrence. Once the
coefficient equation holds at every prime away from N, the entire pattern is
determined by its values at integers supported on primes dividing N. -/
theorem hecke_pattern_levelPart (N : ℕ) (e : ℕ → K)
    (hecke : ∀ r, r.Prime → ¬ r ∣ N → ∀ n > 0,
      patternU r e n + patternB r e n = e n + (r : K) * e n)
    (n : ℕ) (hn : 0 < n) : e n = e (levelPart N n) := by
  have remove (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) (m : ℕ) (hm : 0 < m) :
      e (m * l.prod) = e (m * (l.filter (· ∣ N)).prod) := by
    induction l generalizing m with
    | nil => simp
    | cons p ps ih =>
      have hp : Nat.Prime p := hl p (by simp)
      have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hl q (by simp [hq])
      by_cases hd : p ∣ N
      · simpa [List.filter_cons, hd, Nat.mul_assoc] using ih hps (m * p) (Nat.mul_pos hm hp.pos)
      · simp only [List.prod_cons, List.filter_cons, hd, decide_false, Bool.false_eq_true,
          ite_false]
        calc
          e (m * (p * ps.prod)) = e ((m * ps.prod) * p) := by rw [mul_right_comm, mul_assoc]
          _ = e (m * ps.prod) := by
            apply hecke_recurrence p hp.one_lt e e (hecke p hp hd)
            apply Nat.mul_pos hm
            exact List.prod_pos (fun q hq => (hps q hq).pos)
          _ = e (m * (ps.filter (· ∣ N)).prod) := ih hps m hm
  simpa [levelPart, Nat.prod_primeFactorsList hn.ne'] using
    remove n.primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) 1 (by decide)

/-- The operator (1 − r⁻¹ Bᵣ Uᵣ) on patterns in residue characteristic prime to r. -/
def depletion (r : ℕ) (e : ℕ → K) (n : ℕ) : K :=
  e n - (r : K)⁻¹ * patternB r (patternU r e) n

theorem depletion_of_not_dvd {r n : ℕ} (e : ℕ → K) (hn : ¬ r ∣ n) :
    depletion r e n = e n := by
  simp [depletion, patternB, hn]

theorem depletion_at_multiple {r : ℕ} (e : ℕ → K) (hr : 0 < r) (hunit : (r : K) ≠ 0)
    (n : ℕ) :
    depletion r e (n * r) = if r ∣ n then 0 else -(r : K)⁻¹ * e n := by
  by_cases hd : r ∣ n <;>
    simp [depletion, patternB, patternU, Nat.mul_div_cancel _ hr, hd, mul_add, hunit]

theorem depletion_at_square_multiple {r : ℕ} (e : ℕ → K)
    (hr : 0 < r) (hunit : (r : K) ≠ 0) (n : ℕ) :
    depletion r e (n * r ^ 2) = 0 := by
  rw [pow_two, ← Nat.mul_assoc, depletion_at_multiple e hr hunit]
  simp

theorem patternU_depletion {r : ℕ} (e : ℕ → K) (hr : 0 < r) (hunit : (r : K) ≠ 0) :
    patternU r (depletion r e) = 0 := by
  funext n
  by_cases hd : r ∣ n <;>
    simp [patternU, depletion_at_multiple e hr hunit, hd, depletion_of_not_dvd, hunit]

theorem depletion_idempotent {r : ℕ} (e : ℕ → K) (hr : 0 < r) (hunit : (r : K) ≠ 0) :
    depletion r (depletion r e) = depletion r e := by
  funext n
  change depletion r e n - (r : K)⁻¹ * patternB r (patternU r (depletion r e)) n = depletion r e n
  rw [patternU_depletion e hr hunit]
  simp [patternB]

end Patterns

end OggCES.J0
