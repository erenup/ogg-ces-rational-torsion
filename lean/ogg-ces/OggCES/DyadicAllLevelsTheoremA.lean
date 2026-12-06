import OggCES.EvenNoConstant
import OggCES.CubicTwoThreePrimary
import OggCES.PrimeLevelTorsionAssembly

/-! # The rational cuspidal equalities at two for every positive level -/

noncomputable section
namespace OggCES.J0.UpstreamModular

theorem two_primary_all_levels (N : ℕ) [NeZero N] :
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J 2
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P :=
  primary_equalities_of_open_factorization Nat.prime_two
    (DyadicCharacter.dyadic_factorization_all DyadicCharacter.no_constant (NeZero.pos N))

theorem primary_equalities_away_three {ℓ : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ 3)
    (N : ℕ) [NeZero N] :
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J ℓ
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P := by
  by_cases two : ℓ = 2
  · subst ℓ
    exact two_primary_all_levels N
  · have lb := (Fact.out : ℓ.Prime).two_le
    have four : ℓ ≠ 4 := by
      rintro rfl
      exact (by decide : ¬Nat.Prime 4) Fact.out
    exact three_primary (by omega) N

/-- The full rational torsion and cuspidal subgroups at every level supported on 2 and 3. -/
theorem theoremA_two_three_levels (a b : ℕ) :
    AddCommGroup.torsion (rationalJZero (3^b*2^a)) = geometricCuspidalPoints (3^b*2^a) ∧
      geometricCuspidalPoints (3^b*2^a) = rationalCuspidalPoints (3^b*2^a) :=
  theoremA_of_two_three_factorizations (3^b*2^a)
    (DyadicCharacter.dyadic_factorization_all DyadicCharacter.no_constant (by positivity))
    (CubicDescent.cubic_factorization_two_three_all a b)

end OggCES.J0.UpstreamModular

