import Theorems.Thm_ModularCurve_dedekindPsi_mul_of_coprime
import OggCES.GammaZeroFifteenCusps
import OggCES.GammaZeroGenusOneFibreCount
import OggCES.GenusOnePrimeTorsion
import OggCES.GammaOneRationalWeilBound
import OggCES.GammaZeroPrimePowerTransfer
import OggCES.CubicInertPrimaryReduction

/-! # The full rational torsion theorem at every level 3ᵃ times 5 -/

noncomputable section
namespace ModularCurve.Cuspidal
open AlgebraicCurve

private theorem genus_fifteen : genusFF (AlgebraicClosure ℚ) (modularFunctionFieldBar 15) = 1 := by
  let := hasCanonicalDivisor_modularFunctionFieldBar 15
  rw [← genus_eq_genusFF_modularFunctionFieldBar]
  have two : nuTwo 15 = 0 := by rw [nuTwo, Nat.card_eq_fintype_card]; decide
  have three : nuThree 15 = 0 := by rw [nuThree, Nat.card_eq_fintype_card]; decide
  have cusp : cuspCount 15 = 4 := by decide
  have psi : dedekindPsi 15 = 24 := by
    change dedekindPsi (3*5) = 24
    rw [dedekindPsi_mul_of_coprime 3 5 (by decide), dedekindPsi_prime Nat.prime_three,
      dedekindPsi_prime (by decide : Nat.Prime 5)]
  have g : genusFormula 15 = 1 := by rw [genusFormula, psi, two, three, cusp]; norm_num
  exact_mod_cast (genus_modularFunctionFieldBar_eq_genusFormula 15).trans g

/-- Four distinct rational cusps and the genus-one Weil bound in characteristic
two exclude rational three-primary torsion at level fifteen. -/
theorem three_primary_fifteen_eq_bot : AddCommGroup.primaryComponent (rationalPoints 15) 3 = ⊥ := by
  let S := {w : Place (ZMod 2) (modularFunctionFieldFullC (ZMod 2) 15) // w.deg = 1}
  obtain ⟨pos, bound, each⟩ := genus_one_prime_field_bound 15 2 (by decide) genus_fifteen
  have : Finite S := Nat.finite_of_card_ne_zero pos.ne'
  obtain ⟨e, _⟩ := four_rational_cusps_fifteen (ZMod 2) (by decide) (by decide)
  have lower : 4 ≤ Nat.card S := by simpa only [Nat.card_fin] using (Nat.card_le_card_of_injective e e.injective)
  have root : Real.sqrt 2 < 3 / 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have small : (1 + Real.sqrt 2)^2 < (6 : ℝ) := by
    nlinarith only [root, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have upper : Nat.card S < 6 := by exact_mod_cast bound.trans_lt small
  apply OggCES.J1.GoodReduction.primary_eq_bot_of_card_dvd Nat.prime_three (each 3 Nat.prime_three (by decide)).2
  change ¬3 ∣ Nat.card S
  omega

end ModularCurve.Cuspidal

namespace OggCES.J0.UpstreamModular
open ModularCurve

/-- At every level 3ᵃ·5, including the shallow base 15, the full rational
torsion, rational classes supported at geometric cusps, and classes of rational
cuspidal divisors agree. -/
theorem theoremA_three_power_times_five (a : ℕ) :
    AddCommGroup.torsion (rationalJZero (3^a*5)) = geometricCuspidalPoints (3^a*5) ∧
      geometricCuspidalPoints (3^a*5) = rationalCuspidalPoints (3^a*5) := by
  have lower : AddCommGroup.primaryComponent (rationalJZero 15) 3 ≤ rationalCuspidalPoints 15 := by
    change AddCommGroup.primaryComponent (Cuspidal.rationalPoints 15) 3 ≤ _
    rw [Cuspidal.three_primary_fifteen_eq_bot]
    exact bot_le
  cases a with
  | zero =>
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact theoremA_prime_power 5 1
  | succ k =>
    apply theoremA_of_two_three_factorizations _ (open_factorization_away_three (by decide : 2 ≠ 3) _)
    cases k with
    | zero => exact (open_factorization_iff_primary Nat.prime_three).mpr lower
    | succ k =>
      apply inert_factorization_of_primary_base (K := 5) (by decide) _ (fun _ => lower) k (by positivity) rfl
      intro q prime divides
      have eq := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 5)).mp divides
      subst q
      decide

end OggCES.J0.UpstreamModular
