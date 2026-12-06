import OggCES.CubicSingleThreeTwoPower
import OggCES.CubicDepletedInduction
import OggCES.CubicEvenInteriorOrder

/-! # The cubic factorization and three-primary equality at levels 3ᵇ·2ᵃ for b ≤ 2 -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc UpstreamModular ModularCurve

private theorem splits_depleted_nine {N : ℕ} (np : 0 < N) (k : ℕ) (shape : N = 9*2^k)
    (sq : 4 ∣ 2^k) (f : Functions N) (allowed : Allowed (openDivisor np.ne') 3 f)
    (dep : patternU 2 (rationalFourierPattern 3 N f) = 0) : Splits (openDivisor np.ne') 3 f := by
  let M := 3*2^k
  have mp : 0 < M := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have lev : N = 3*M := shape.trans (by dsimp only [M]; ring)
  clear shape
  subst N
  have three : 3 ∣ M := dvd_mul_right 3 _
  have four : 4 ∣ M := sq.trans (dvd_mul_left (2^k) 3)
  have even : 2 ∣ M := (by decide : 2 ∣ 4).trans four
  let I : Set ℕ := {2}
  have primes (s : ℕ) (m : s ∈ I) : s.Prime ∧ s ≠ 3 := by
    obtain rfl : s = 2 := m
    decide
  apply splits_depleted_of_lower mp three I primes ⟨2, rfl, four.trans (dvd_mul_left M 3)⟩ _ f
    (interior_of_open np f allowed)
  · intro s hs
    obtain rfl : s = 2 := hs
    exact dep
  · intro v iv _
    obtain ⟨D, hd⟩ := (open_iff_interior_even mp even v).mpr iv
    exact cubic_factorization_three_two_power k v D hd

private theorem factor_at (k : ℕ) {N : ℕ} (np : 0 < N) (shape : N = 9*2^k) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  induction k generalizing N with
  | zero =>
    obtain rfl : N = 9 := by simpa using shape
    exact unit_factorization_genus_zero (N := 9) (by decide) 3
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      obtain rfl : N = 18 := by simpa using shape
      exact unit_factorization_genus_zero (N := 18) (by decide) 3
    let M := 9*2^k
    have mp : 0 < M := Nat.mul_pos (by decide) (pow_pos (by decide) _)
    have two : 2 ∣ M := (dvd_pow_self 2 zero).trans (dvd_mul_left (2^k) 9)
    have lev : 9*2^(k+1) = 2*M := by dsimp only [M]; rw [pow_succ']; ring
    have change_level := shape.trans lev
    clear shape
    subst N
    apply factorization_of_square_depletion (r := 2) mp two (by decide) (ih mp rfl)
    exact splits_depleted_nine (Nat.mul_pos Nat.prime_two.pos mp) (k+1) lev.symm
      (by rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 (dvd_pow_self 2 zero))

/-- Theorem C(ii) holds for every level 9·2ᵏ and every function with triple open divisor. -/
theorem cubic_factorization_nine_two_power (k : ℕ) :
    OggCES.UnitFactorization (openDivisor (N := 9*2^k) (by positivity)) 3 :=
  factor_at k (by positivity) rfl

/-- Cubic factorization for all levels supported on two and three with 3-adic exponent at most two. -/
theorem cubic_factorization_two_three (a b : ℕ) (hb : b ≤ 2) :
    OggCES.UnitFactorization (openDivisor (N := 3^b*2^a) (by positivity)) 3 := by
  obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  · have base {N : ℕ} (hn : N ≠ 0) (eqn : N = 2^a) :
          OggCES.UnitFactorization (openDivisor hn) 3 := by
        subst N
        exact cubic_factorization_two_power a
    exact base (N := 3^0*2^a) (by positivity) (by simp)
  · exact cubic_factorization_three_two_power a
  · exact cubic_factorization_nine_two_power a

end OggCES.J0.CubicDescent

namespace OggCES.J0.UpstreamModular

/-- For all levels 3ᵇ·2ᵃ with b ≤ 2, the three rational subgroups in Theorem A
have equal three-primary parts on the modular Jacobian. -/
theorem three_primary_at_two_three_level (a b : ℕ) (hb : b ≤ 2) :
    let N := 3^b*2^a
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J 3
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P :=
  primary_equalities_of_open_factorization (by decide : Nat.Prime 3) (CubicDescent.cubic_factorization_two_three a b hb)

end OggCES.J0.UpstreamModular

