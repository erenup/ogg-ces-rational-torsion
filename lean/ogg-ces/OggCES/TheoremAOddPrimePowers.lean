import OggCES.DyadicOddPrimePowerInduction
import OggCES.CubicInertPrimePower
import OggCES.PrimeLevelTorsionAssembly
import OggCES.CubicSplitPrimeLevels

/-! # Actual rational torsion at powers of small odd primes -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open IntegralFourier FourierDivisor DyadicCharacter CubicDescent

/-- The cubic factorization at every power of 5, 11 and 17. These primes
are inert modulo three. The genus-zero computation or the coprime rational
torsion order discharges the base case. -/
theorem cubic_five_eleven_seventeen_power {p : ℕ} (hp : p=5 ∨ p=11 ∨ p=17) (b : ℕ)
    (np : 0<p^b) : OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  rcases hp with rfl | rfl | rfl
  · exact cubic_inert_prime_powers (by decide : Nat.Prime 5) (by decide)
      (unit_factorization_genus_zero (N:=5) (by decide) 3) b
  · exact cubic_inert_prime_powers (by decide : Nat.Prime 11) (by decide)
      (factorization_at_eleven_or_seventeen Nat.prime_three (Or.inl rfl) (by decide)) b
  · exact cubic_inert_prime_powers (by decide : Nat.Prime 17) (by decide)
      (factorization_at_eleven_or_seventeen Nat.prime_three (Or.inr rfl) (by decide)) b

/-- The dyadic factorization at every power of 7 and 11, using the inert
quadratic kernel and the norm descent above level p. -/
theorem dyadic_seven_eleven_power {p : ℕ} (hp : p=7 ∨ p=11) (b : ℕ) (np : 0<p^b) :
    OggCES.UnitFactorization (openDivisor np.ne') 2 := by
  rcases hp with rfl | rfl
  · exact dyadic_inert_prime_powers (by decide : Nat.Prime 7) (by decide)
      (unit_factorization_genus_zero (N:=7) (by decide) 2) b
  · exact dyadic_inert_prime_powers (by decide : Nat.Prime 11) (by decide)
      (factorization_at_eleven_or_seventeen Nat.prime_two (Or.inl rfl) (by decide)) b

/-- Theorem A at every power of seven or eleven, with no prime-primary
restriction and no auxiliary geometric or prime-level assumption. -/
theorem theoremA_at_seven_eleven_power (p b : ℕ) (hp : p=7 ∨ p=11) :
    letI : NeZero (p^b) := ⟨pow_ne_zero _ (by rcases hp with rfl | rfl <;> decide)⟩
    AddCommGroup.torsion (rationalJZero (p^b)) = geometricCuspidalPoints (p^b) ∧
      geometricCuspidalPoints (p^b) = rationalCuspidalPoints (p^b) := by
  have prime : p.Prime := by rcases hp with rfl | rfl <;> decide
  let : NeZero (p^b) := ⟨pow_ne_zero _ prime.ne_zero⟩
  apply theoremA_of_two_three_factorizations
  · exact dyadic_seven_eleven_power hp b (pow_pos prime.pos _)
  · rcases hp with rfl | rfl
    · apply cubic_factorization_without_inert (by positivity : 0<7^b)
      intro q hq dvd _
      have eqn := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow dvd)
      rw [eqn]; decide
    · exact cubic_five_eleven_seventeen_power (Or.inr (Or.inl rfl)) _ (by positivity)

end OggCES.J0.UpstreamModular

