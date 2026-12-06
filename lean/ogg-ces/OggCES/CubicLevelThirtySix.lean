import OggCES.CubicDepletedInduction
import OggCES.CubicRemoveSquareDepletion
import OggCES.CubicEvenInteriorOrder
import OggCES.GenusZeroUnitFactorization
import OggCES.PrimaryFromOpenFactorization

/-! # Cubic unit factorization and the three-primary Ogg equality at level 36 -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier PadicDisc FourierDivisor LargePrime UpstreamModular ModularCurve

/-- For N=12·3ᵏ the U₂-depleted part of A(N) factors into a rational modular
unit times a cube. At the initial level X₀(12) has genus zero. -/
theorem splits_two_depleted_tower (k : ℕ) {N : ℕ} (np : 0 < N) (shape : N = 3^k*12)
    (f : Functions N) (inside : InteriorMultiple 3 f)
    (dep : patternU 2 (rationalFourierPattern 3 N f) = 0) : Splits (openDivisor np.ne') 3 f := by
  induction k generalizing N with
  | zero =>
    obtain rfl : N = 12 := by simpa using shape
    obtain ⟨E, he⟩ := (open_iff_interior_even np (by decide) f).mpr inside
    exact unit_factorization_genus_zero (N := 12) (by decide) 3 f E he
  | succ k ih =>
    let M := 3^k*12
    have mp : 0 < M := Nat.mul_pos (pow_pos (by decide : 0 < 3) _) (by decide)
    have three : 3 ∣ M := dvd_mul_of_dvd_right (by decide : 3 ∣ 12) _
    have four : 4 ∣ M := dvd_mul_of_dvd_right (by decide : 4 ∣ 12) _
    have lev : N = 3*M := shape.trans (by simp [M, pow_succ', Nat.mul_assoc])
    clear shape
    subst N
    let I : Set ℕ := {2}
    have primes (s : ℕ) (hs : s ∈ I) : s.Prime ∧ s ≠ 3 := by
      obtain rfl : s = 2 := hs
      decide
    apply splits_depleted_of_lower mp three I primes ⟨2, rfl, four.trans (dvd_mul_left M 3)⟩ _ f inside
    · intro s hs
      obtain rfl : s = 2 := hs
      exact dep
    · intro v iv dv
      exact ih mp rfl v iv (dv 2 rfl)

/-- Theorem C(ii) for X₀(36), with no depletion hypothesis. The level-18 field norm
accounts for the deleted coefficients and the remaining factor descends to level 12. -/
theorem cubic_factorization_36 : OggCES.UnitFactorization (openDivisor (N := 36) (by decide)) 3 := by
  apply factorization_of_square_depletion (r := 2) (M := 18) (by decide) (by decide) (by decide)
    (unit_factorization_genus_zero (N := 18) (by decide) 3)
  intro f allowed dep
  exact splits_two_depleted_tower 1 (by decide : 0 < 36) (by decide) f
    (interior_of_open (by decide : 0 < 36) f allowed) dep

end OggCES.J0.CubicDescent

namespace OggCES.J0.UpstreamModular

/-- The rational torsion, rational geometric cuspidal classes and rational cuspidal
divisor classes have the same 3-primary part on the actual Jacobian J₀(36). -/
theorem three_primary_at_36 :
    let J := rationalJZero 36
    let P := AddCommGroup.primaryComponent J 3
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints 36 ⊓ P ∧
      geometricCuspidalPoints 36 ⊓ P = rationalCuspidalPoints 36 ⊓ P :=
  primary_equalities_of_open_factorization (by decide : Nat.Prime 3) CubicDescent.cubic_factorization_36

end OggCES.J0.UpstreamModular

