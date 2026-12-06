/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalCuspidal
import Theorems.Thm_AlgebraicCurve_Pic0_subsingleton_of_genusFF_eq_zero
import Theorems.Thm_ModularCurve_essFiniteType_modularFunctionFieldBar
import Theorems.Thm_ModularCurve_genus_eq_genusFF_modularFunctionFieldBar
import Theorems.Thm_ModularCurve_genus_modularFunctionFieldBar_eq_genusFormula
import Theorems.Thm_ModularCurve_hasCanonicalDivisor_modularFunctionFieldBar
import Theorems.Thm_ModularCurve_isCurveOver_modularFunctionFieldBar
import Mathlib.GroupTheory.Torsion

/-!
# The geometric Jacobian at the genus-zero levels

The genus formula for the modular function field and the genus-zero case of
Riemann–Roch imply that its entire degree-zero divisor class group vanishes.
-/

noncomputable section

namespace ModularCurve

open AlgebraicCurve

/-- Vanishing of the numerical modular genus makes the geometric Jacobian trivial. -/
theorem jZero_subsingleton_of_genusFormula_eq_zero (N : ℕ) [NeZero N]
    (hg : genusFormula N = 0) : Subsingleton (JZero N) := by
  let := isCurveOver_modularFunctionFieldBar N
  let := essFiniteType_modularFunctionFieldBar N
  let := hasCanonicalDivisor_modularFunctionFieldBar N
  apply Pic0.subsingleton_of_genusFF_eq_zero
  rw [← genus_eq_genusFF_modularFunctionFieldBar N]
  exact_mod_cast (genus_modularFunctionFieldBar_eq_genusFormula N).trans hg

/-- The positive levels used in the genus-zero calculation. -/
def genusZeroLevels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 25}

private theorem dedekindPsi_eq_bounded_sum (N : ℕ) :
    dedekindPsi N = ∑ d ∈ N.divisors with
      (∀ t ∈ Finset.range (d + 1), t * t ∣ d → t = 1), N / d := by
  unfold dedekindPsi
  congr 1
  apply Finset.filter_congr
  intro d hd
  constructor
  · intro h t _ ht
    exact Nat.isUnit_iff.mp (h t ht)
  · intro h t ht
    have htd : t ∣ d := (dvd_mul_right t t).trans ht
    have hle := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) htd
    exact Nat.isUnit_iff.mpr (h t (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) ht)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
/-- Evaluate the genus formula at each of the fifteen listed levels. -/
theorem genusFormula_eq_zero_of_mem_genusZeroLevels {N : ℕ} (hN : N ∈ genusZeroLevels) :
    genusFormula N = 0 := by
  suffices h : 12 + dedekindPsi N = 3 * nuTwo N + 4 * nuThree N + 6 * cuspCount N by
    have hq : (12 : ℚ) + dedekindPsi N = 3 * (nuTwo N : ℚ) + 4 * nuThree N + 6 * cuspCount N := by
      exact_mod_cast h
    unfold genusFormula
    linarith
  rw [dedekindPsi_eq_bounded_sum]
  simp only [genusZeroLevels, Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals
    rw [nuTwo, nuThree, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide

/-- Every geometric degree-zero divisor class vanishes at each listed level. -/
theorem jZero_subsingleton_at_genus_zero_levels {N : ℕ} [NeZero N]
    (hN : N ∈ genusZeroLevels) : Subsingleton (JZero N) :=
  jZero_subsingleton_of_genusFormula_eq_zero N (genusFormula_eq_zero_of_mem_genusZeroLevels hN)

/-- The full rational torsion subgroup at these levels is trivial at every prime. -/
theorem rational_torsion_eq_bot_at_genus_zero_levels {N : ℕ} [NeZero N]
    (hN : N ∈ genusZeroLevels) :
    AddCommGroup.torsion (FixedPoints.addSubgroup (Gal(AlgebraicClosure ℚ/ℚ)) (JZero N)) = ⊥ := by
  let := jZero_subsingleton_at_genus_zero_levels hN
  exact Subsingleton.elim _ _

/-- Both equalities of Theorem A at the fifteen genus-zero levels, for the full
torsion subgroup. -/
theorem torsion_eq_cuspidal_at_genus_zero_levels {N : ℕ} [NeZero N]
    (hN : N ∈ genusZeroLevels) :
    AddCommGroup.torsion (Cuspidal.rationalPoints N) = Cuspidal.geometricClasses N ∧
      Cuspidal.geometricClasses N = Cuspidal.rationalClasses N := by
  let := jZero_subsingleton_at_genus_zero_levels hN
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

#print axioms jZero_subsingleton_at_genus_zero_levels
#print axioms rational_torsion_eq_bot_at_genus_zero_levels
#print axioms torsion_eq_cuspidal_at_genus_zero_levels

end ModularCurve
