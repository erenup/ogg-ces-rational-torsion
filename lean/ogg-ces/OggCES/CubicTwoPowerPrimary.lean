import OggCES.CubicEvenJUnit
import OggCES.CubicRemoveSquareDepletion
import OggCES.CubicTwoPowerPatterns
import OggCES.GenusZeroUnitFactorization
import OggCES.PrimaryFromOpenFactorization

/-! # The three-primary Ogg equality on the tower X₀(2ᵏ) -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier PadicDisc FourierDivisor LargePrime TernaryUnits UpstreamModular ModularCurve

private theorem split_depleted_at {N : ℕ} (np : 0 < N) (k : ℕ) (shape : N = 2^k) (four : 4 ∣ N)
    (f : Functions N) (allowed : Allowed (openDivisor np.ne') 3 f)
    (dep : patternU 2 (rationalFourierPattern 3 N f) = 0) : Splits (openDivisor np.ne') 3 f := by
  subst N
  exact splits_even_of_realized np ((by decide : 2 ∣ 4).trans four) f allowed
    (realized_two_power_depleted k four f allowed dep)

private theorem split_at_power (k : ℕ) {N : ℕ} (np : 0 < N) (shape : N = 2^k) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  induction k generalizing N with
  | zero =>
    obtain rfl : N = 1 := by simpa using shape
    exact unit_factorization_genus_zero (N := 1) (by decide) 3
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      obtain rfl : N = 2 := by simpa using shape
      exact unit_factorization_genus_zero (N := 2) (by decide) 3
    let M := 2^k
    have mp : 0 < M := pow_pos (by decide : 0 < 2) _
    have two : 2 ∣ M := dvd_pow_self 2 zero
    have lev : N = 2*M := shape.trans (pow_succ' 2 k)
    clear shape
    subst N
    apply factorization_of_square_depletion (r := 2) mp two (by decide) (ih mp rfl)
    exact split_depleted_at (Nat.mul_pos Nat.prime_two.pos mp) (k+1) (pow_succ' 2 k).symm (Nat.mul_dvd_mul_left 2 two)

/-- Every rational function on X₀(2ᵏ) with triple open divisor is a rational
modular unit times a cube, with arbitrary k and no depletion hypothesis. -/
theorem cubic_factorization_two_power (k : ℕ) :
    OggCES.UnitFactorization (openDivisor (N := 2^k) (by positivity)) 3 :=
  split_at_power k (pow_pos (by decide : 0 < 2) _) rfl

end OggCES.J0.CubicDescent

namespace OggCES.J0.UpstreamModular

/-- The three-primary part of Theorem A holds on every actual Jacobian J₀(2ᵏ). -/
theorem three_primary_at_two_power (k : ℕ) :
    let J := rationalJZero (2^k)
    let P := AddCommGroup.primaryComponent J 3
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints (2^k) ⊓ P ∧
      geometricCuspidalPoints (2^k) ⊓ P = rationalCuspidalPoints (2^k) ⊓ P :=
  primary_equalities_of_open_factorization (by decide : Nat.Prime 3) (CubicDescent.cubic_factorization_two_power k)

end OggCES.J0.UpstreamModular

