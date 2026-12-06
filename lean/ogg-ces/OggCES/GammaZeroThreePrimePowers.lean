import OggCES.CubicSingleThreeInertPower
import OggCES.GammaZeroThreeFiveLevels

/-! # The shallow ternary input for all levels supported on three and one prime -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open FourierDivisor CubicDescent

private theorem primary_le_of_equalities {N : ℕ} [NeZero N]
    (h : AddCommGroup.torsion (rationalJZero N) = geometricCuspidalPoints N ∧
      geometricCuspidalPoints N = rationalCuspidalPoints N) :
    AddCommGroup.primaryComponent (rationalJZero N) 3 ≤ rationalCuspidalPoints N := by
  rw [← h.2, ← h.1]
  rintro x ⟨k, hk⟩
  exact (AddCommGroup.mem_torsion x).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨3^k, pow_pos (by decide) _, hk⟩)

private theorem primary_level_congr {L N : ℕ} [NeZero L] [NeZero N] (eq : L = N)
    (h : AddCommGroup.primaryComponent (rationalJZero L) 3 ≤ rationalCuspidalPoints L) :
    AddCommGroup.primaryComponent (rationalJZero N) 3 ≤ rationalCuspidalPoints N := by
  subst N
  exact h

private theorem ternary_inert_powers {p : ℕ} [Fact p.Prime] (res : (p : ZMod 3) = -1)
    (base : AddCommGroup.primaryComponent (rationalJZero (3*p)) 3 ≤ rationalCuspidalPoints (3*p))
    (a b : ℕ) {N : ℕ} (np : 0 < N) (shape : N = 3^a*p^b) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  have prime : p.Prime := Fact.out
  have basic : OggCES.UnitFactorization (openDivisor prime.ne_zero) 3 := by
    apply (open_factorization_iff_primary Nat.prime_three).mpr
    have h := primary_le_of_equalities (theoremA_prime_power p 1)
    exact primary_level_congr (pow_one p) h
  have atThree := (open_factorization_iff_primary Nat.prime_three).mpr base
  have low := cubic_single_three_inert_powers prime res basic atThree b
  cases a with
  | zero =>
    obtain rfl : N = p^b := by simpa only [pow_zero, one_mul] using shape
    exact cubic_inert_prime_powers prime res basic b
  | succ a =>
    cases a with
    | zero =>
      obtain rfl : N = 3*p^b := by simpa only [Nat.zero_add, pow_one] using shape
      exact low
    | succ k =>
      apply inert_factorization_of_primary_base (K := p^b) (pow_pos prime.pos _)
        _ (fun _ => (open_factorization_iff_primary Nat.prime_three).mp low) k np shape
      intro q hq dq
      have eq := (Nat.prime_dvd_prime_iff_eq hq prime).mp (hq.dvd_of_dvd_pow dq)
      subst q
      exact res.trans (by decide)

/-- For each prime p, proving Theorem A at every 3ᵃpᵇ is equivalent to the single
three-primary containment at level 3p. This includes the mixed cases with 9 dividing
the level as well as arbitrary powers of the other prime. -/
theorem theoremA_three_prime_powers_iff_shallow (p : ℕ) [Fact p.Prime] :
    (∀ a b : ℕ, AddCommGroup.torsion (rationalJZero (3^a*p^b)) = geometricCuspidalPoints (3^a*p^b) ∧
      geometricCuspidalPoints (3^a*p^b) = rationalCuspidalPoints (3^a*p^b)) ↔
    AddCommGroup.primaryComponent (rationalJZero (3*p)) 3 ≤ rationalCuspidalPoints (3*p) := by
  have prime : p.Prime := Fact.out
  constructor
  · intro all
    exact primary_level_congr (by simp only [pow_one] : 3^1*p^1 = 3*p) (primary_le_of_equalities (all 1 1))
  intro base a b
  apply theoremA_of_two_three_factorizations _ (open_factorization_away_three (by decide : 2 ≠ 3) _)
  have np : 0 < 3^a*p^b := Nat.mul_pos (pow_pos (by decide) _) (pow_pos prime.pos _)
  by_cases res : (p : ZMod 3) = -1
  · exact ternary_inert_powers res base a b np rfl
  apply cubic_factorization_without_inert np
  intro q hq d ne
  have qp : q = p := by
    rcases hq.dvd_mul.mp d with d | d
    · exact (ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow d))).elim
    · exact (Nat.prime_dvd_prime_iff_eq hq prime).mp (hq.dvd_of_dvd_pow d)
  subst q
  have nz : (p : ZMod 3) ≠ 0 := fun z => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
    ((ZMod.natCast_eq_zero_iff p 3).mp z)).symm
  exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x ≠ -1 → x = 1) _ nz res

/-- The complete rational torsion and cuspidal equalities at every 3ᵃ5ᵇ,
with no hypotheses on the exponents and no external torsion input. -/
theorem theoremA_three_five_powers (a b : ℕ) :
    AddCommGroup.torsion (rationalJZero (3^a*5^b)) = geometricCuspidalPoints (3^a*5^b) ∧
      geometricCuspidalPoints (3^a*5^b) = rationalCuspidalPoints (3^a*5^b) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply (theoremA_three_prime_powers_iff_shallow 5).mpr _ a b
  change AddCommGroup.primaryComponent (ModularCurve.Cuspidal.rationalPoints 15) 3 ≤ _
  rw [ModularCurve.Cuspidal.three_primary_fifteen_eq_bot]
  exact bot_le

end OggCES.J0.UpstreamModular
