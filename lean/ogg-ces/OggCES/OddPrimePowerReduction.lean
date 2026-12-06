import OggCES.DyadicSplitPrimeKernel
import OggCES.TheoremAOddPrimePowers

/-! # Reduction of Theorem A at odd prime powers to the prime level -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open IntegralFourier FourierDivisor DyadicCharacter CubicDescent

/-- For the cubic factorization at powers of any prime p the prime level
suffices. When the prime is three or split modulo three the existing
unconditional split-level theorem already gives every power. -/
theorem cubic_powers_of_prime_level {p : ℕ} (prime : p.Prime)
    (base : OggCES.UnitFactorization (openDivisor prime.ne_zero) 3) (b : ℕ) :
    OggCES.UnitFactorization (openDivisor (N:=p^b) (pow_ne_zero _ prime.ne_zero)) 3 := by
  by_cases inert : (p:ZMod 3)= -1
  · exact cubic_inert_prime_powers prime inert base b
  apply cubic_factorization_without_inert (pow_pos prime.pos b)
  intro q hq dvd away
  have same := (Nat.prime_dvd_prime_iff_eq hq prime).mp (hq.dvd_of_dvd_pow dvd)
  subst q
  have nz : (p:ZMod 3)≠0 := fun z ↦ away (((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
    ((ZMod.natCast_eq_zero_iff p 3).mp z)).symm)
  exact (by decide : ∀ x : ZMod 3, x≠0 → x≠ -1 → x=1) _ nz inert

/-- The two prime-level open-divisor factorizations imply the equality
of all three complete groups on every power of that odd prime. -/
theorem theoremA_at_odd_prime_power_of_factorizations {p : ℕ} (prime : p.Prime) (odd : Odd p)
    (two : OggCES.UnitFactorization (openDivisor prime.ne_zero) 2)
    (three : OggCES.UnitFactorization (openDivisor prime.ne_zero) 3) (b : ℕ) :
    letI : NeZero (p^b) := ⟨pow_ne_zero _ prime.ne_zero⟩
    AddCommGroup.torsion (rationalJZero (p^b))=geometricCuspidalPoints (p^b) ∧
      geometricCuspidalPoints (p^b)=rationalCuspidalPoints (p^b) := by
  let : NeZero (p^b) := ⟨pow_ne_zero _ prime.ne_zero⟩
  exact theoremA_of_two_three_factorizations _ (dyadic_all_odd_prime_powers prime odd two b)
    (cubic_powers_of_prime_level prime three b)

/-- Mazur's prime-level conclusion for p suffices for Theorem A at every
power of p. The hypothesis concerns only the actual group J₀(p)(ℚ). -/
theorem theoremA_at_odd_prime_powers_of_prime {p : ℕ} [Fact p.Prime] (odd : Odd p)
    (base : AddCommGroup.torsion (rationalJZero p) ≤ rationalCuspidalPoints p) (b : ℕ) :
    letI : NeZero (p^b) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    AddCommGroup.torsion (rationalJZero (p^b))=geometricCuspidalPoints (p^b) ∧
      geometricCuspidalPoints (p^b)=rationalCuspidalPoints (p^b) := by
  have sub (q : ℕ) (hq : q.Prime) : OggCES.UnitFactorization (openDivisor (NeZero.ne p)) q := by
    apply (open_factorization_iff_primary hq).mpr
    rintro x ⟨k,hk⟩
    exact base ((AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨q^k,pow_pos hq.pos _,hk⟩))
  exact theoremA_at_odd_prime_power_of_factorizations Fact.out odd (sub 2 Nat.prime_two) (sub 3 Nat.prime_three) b

end OggCES.J0.UpstreamModular

