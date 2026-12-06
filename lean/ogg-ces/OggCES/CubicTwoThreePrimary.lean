import OggCES.CubicDeepNoTameInduction
import OggCES.CubicNineTwoPowerPrimary
import UnifiedTheoremA

/-! # Cubic modular units and odd-primary Ogg equalities on the full 2,3 tower -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor

/-- All rational functions with triple open divisor are modular units times cubes
at every level 3ᵇ·2ᵃ, with both exponents arbitrary. -/
theorem cubic_factorization_two_three_all (a b : ℕ) :
    OggCES.UnitFactorization (openDivisor (N:=3^b*2^a) (by positivity)) 3 := by
  by_cases shallow : b ≤ 2
  · exact cubic_factorization_two_three a b shallow
  have cop : Nat.Coprime 3 (2^a) := (by decide : Nat.Coprime 3 2).pow_right a
  have tame : (2^a).totient.Coprime 3 := by
    cases a with
    | zero => decide
    | succ a =>
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      simpa using (by decide : Nat.Coprime 2 3).pow_left a
  exact cubic_factorization_from_nine (pow_pos (by decide : 0 < 2) a) cop tame
    (cubic_factorization_nine_two_power a) (b-2) (by positivity) (by rw [Nat.sub_add_cancel (by omega : 2 ≤ b)])

end OggCES.J0.CubicDescent

namespace OggCES.J0.UpstreamModular

/-- Theorem A at three on every actual modular Jacobian J₀(3ᵇ·2ᵃ). -/
theorem three_primary_at_two_three (a b : ℕ) :
    let N := 3^b*2^a
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J 3
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P :=
  primary_equalities_of_open_factorization (by decide : Nat.Prime 3) (CubicDescent.cubic_factorization_two_three_all a b)

/-- The rational torsion and the two rational cuspidal subgroups agree at each
odd prime on every level with prime factors in {2,3}. -/
theorem odd_primary_at_two_three {ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ ≠ 2) (a b : ℕ) :
    let N := 3^b*2^a
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J ℓ
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P := by
  by_cases h : ℓ = 3
  · subst ℓ
    exact three_primary_at_two_three a b
  · have bound := (Fact.out : ℓ.Prime).two_le
    have four : ℓ ≠ 4 := by
      rintro rfl
      exact (by decide : ¬Nat.Prime 4) Fact.out
    exact three_primary (by omega) (3^b*2^a)

end OggCES.J0.UpstreamModular

