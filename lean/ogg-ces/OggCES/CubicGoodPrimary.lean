import OggCES.TernarySingleThreeInduction
import OggCES.PrimaryFromOpenFactorization
import UnifiedTheoremA

/-! # The three-primary Ogg equality at levels with elliptic points of order three -/

noncomputable section
namespace OggCES.J0.UpstreamModular

/-- The three rational three-primary subgroups in Theorem A coincide at
every positive level whose prime divisors are all congruent to one modulo three. -/
theorem three_primary_at_good_cubic_level (N : ℕ) [NeZero N] (good : TernaryUnits.GoodFactors N) :
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J 3
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P :=
  primary_equalities_of_open_factorization (by decide : Nat.Prime 3)
    (TernaryUnits.cubic_factorization_good (NeZero.pos N) good)

/-- Theorem A at three for every level in the paper's family N_c. -/
theorem three_primary_at_cubic_level (N : ℕ) [NeZero N] (depth : ¬9 ∣ N)
    (factors : ∀ q, q.Prime → q ∣ N → q ≠ 3 → (q : ZMod 3) = 1) :
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J 3
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P :=
  primary_equalities_of_open_factorization (by decide : Nat.Prime 3)
    (TernaryUnits.cubic_factorization_nc (NeZero.pos N) depth factors)

/-- At a level in N_c, Theorem A holds at every odd prime. -/
theorem odd_primary_at_cubic_level {ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ ≠ 2) (N : ℕ) [NeZero N]
    (depth : ¬9 ∣ N) (factors : ∀ q, q.Prime → q ∣ N → q ≠ 3 → (q : ZMod 3) = 1) :
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J ℓ
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P := by
  by_cases three : ℓ = 3
  · subst ℓ
    exact three_primary_at_cubic_level N depth factors
  · have two := (Fact.out : ℓ.Prime).two_le
    have four : ℓ ≠ 4 := by
      rintro rfl
      exact (by decide : ¬Nat.Prime 4) Fact.out
    exact three_primary (by omega) N

end OggCES.J0.UpstreamModular
