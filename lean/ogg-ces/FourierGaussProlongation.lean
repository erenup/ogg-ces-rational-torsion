/-
SPDX-License-Identifier: Apache-2.0
-/
import FourierLevelDegree
import Theorems.Thm_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
import Theorems.Thm_ModularCurve_exists_regularProlongation_laurentBaseChange_qExpFunctionFieldC_residue_div
import Theorems.Thm_ModularCurve_qExpFunctionFieldC_gamma0_eq_qExpFunctionFieldC_gamma0_div_of_sq_dvd
import Theorems.Thm_ModularCurve_qExpFunctionFieldC_gamma0_eq_modularFunctionFieldC_of_not_dvd
import Theorems.Thm_ModularCurve_modularFunctionFieldFullC_le_qExpFunctionFieldC_gamma0
import P2M.Sol.S_ModularCurve_exists_regularProlongation_modularFunctionFieldBar_mul_of_not_dvd

/-!
# The residue field of the Fourier branch at every level

At a valuation of the algebraic constants over p, ratios of integral modular
forms of level Γ₀(N) generate the same residue field as the dilations of j.
At p-power level the successive drops use the U operator on integral forms.
The resulting regular prolongation gives coefficientwise reduction, including
the residue of a quotient with a nonzero reduced denominator.
-/

noncomputable section

namespace ModularCurve

set_option synthInstance.maxHeartbeats 240000

open AlgebraicCurve CongruenceSubgroup IsLocalRing

local notation "Qbar" => AlgebraicClosure ℚ
variable (A : ValuationSubring Qbar)
local notation "κ" => ResidueField A

local instance (N : ℕ) : Algebra κ (qExpFunctionFieldC κ (Gamma0 N)) :=
  (qExpFunctionFieldC κ (Gamma0 N)).toSubalgebra.algebra

local instance (N : ℕ) [NeZero N] : Algebra κ (modularFunctionFieldFullC κ N) :=
  (modularFunctionFieldFullC κ N).toSubalgebra.algebra

private theorem translation_mem (N : ℕ) : ModularGroup.T ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [ModularGroup.T]

open P2MW.S_ModularCurve_exists_regularProlongation_modularFunctionFieldBar_mul_of_not_dvd.W7NQG in
private theorem qExp_gamma0_le_gauss_image (N : ℕ) [NeZero N] :
    qExpFunctionFieldC κ (Gamma0 N) ≤ resField A N := by
  have package := exists_regularProlongation_laurentBaseChange_qExpFunctionFieldC_residue_div
    Qbar A (Gamma0 N) (translation_mem N)
  rw [qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull N] at package
  obtain ⟨R, integral, quotient, _⟩ := package
  intro z hz
  obtain ⟨f, hf⟩ := R.residue_surjective ⟨z, hz⟩
  obtain ⟨a, b, hb, hfrac⟩ := (integral f.val).mp f.property
  let g : gaussRing A N := ⟨f.val, ⟨a, b, hb, hfrac⟩⟩
  have h := quotient f a b hb hfrac
  rw [hf] at h
  refine ⟨g, (resHom_eq A N (f := g) hb hfrac).trans ?_⟩
  exact ((eq_div_iff hb).mpr h).symm

variable (p : ℕ) [hp : Fact p.Prime] (hA : A.LiesOverPrime p)
include hp hA

open P2MW.S_ModularCurve_exists_regularProlongation_modularFunctionFieldBar_mul_of_not_dvd.W7NQG in
private theorem qExp_gamma0_primePower_le (M : ℕ) [NeZero M] (hpM : ¬ p ∣ M) :
    ∀ a : ℕ, qExpFunctionFieldC κ (Gamma0 (p ^ a * M)) ≤ modularFunctionFieldFullC κ M
  | 0 => by
      let := ValuationSubring.charP_residueField_of_liesOverPrime_def (Fact.out : p.Prime) hA
      simpa only [pow_zero, one_mul, qExpFunctionFieldC_gamma0_eq_modularFunctionFieldC_of_not_dvd κ M p hpM]
        using (modularFunctionFieldC_le_full κ M)
  | 1 => by
      rw [pow_one, mul_comm p M]
      exact (qExp_gamma0_le_gauss_image A (M * p)).trans (resField_le_fullC hpM hA)
  | a + 2 => by
      let := ValuationSubring.charP_residueField_of_liesOverPrime_def (Fact.out : p.Prime) hA
      have hsq : p ^ 2 ∣ p ^ (a + 2) * M := ⟨p ^ a * M, by rw [pow_add]; ring⟩
      have hdiv : (p ^ (a + 2) * M) / p = p ^ (a + 1) * M := by
        rw [pow_succ' p (a + 1), mul_assoc, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
      rw [qExpFunctionFieldC_gamma0_eq_qExpFunctionFieldC_gamma0_div_of_sq_dvd κ p _ hsq, hdiv]
      exact qExp_gamma0_primePower_le M hpM (a + 1)

/-- Over the residue field of any valuation of the algebraic constants above p,
integral modular-form ratios and the dilations of j generate the same Fourier
field at every positive level, including levels divisible by p². -/
theorem qExpFunctionFieldC_gamma0_eq_fullC_at_residue (N : ℕ) [NeZero N] :
    qExpFunctionFieldC κ (Gamma0 N) = modularFunctionFieldFullC κ N := by
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def (Fact.out : p.Prime) hA
  let M := ordCompl[p] N
  have : NeZero M := ⟨(Nat.ordCompl_pos p (NeZero.ne N)).ne'⟩
  have hpM : ¬ p ∣ M := Nat.not_dvd_ordCompl (Fact.out : p.Prime) (NeZero.ne N)
  have split : p ^ N.factorization p * M = N := Nat.ordProj_mul_ordCompl_eq_self N p
  refine le_antisymm ?_ (modularFunctionFieldFullC_le_qExpFunctionFieldC_gamma0 κ N)
  calc
    _ = qExpFunctionFieldC κ (Gamma0 (p ^ N.factorization p * M)) :=
      congrArg (fun n => qExpFunctionFieldC κ (Gamma0 n)) split.symm
    _ ≤ modularFunctionFieldFullC κ M := qExp_gamma0_primePower_le A p hA M hpM _
    _ = modularFunctionFieldFullC κ N :=
      ((congrArg (modularFunctionFieldFullC κ) split.symm).trans
        (modularFunctionFieldFullC_char_pow_mul κ p _ M)).symm

/-- On the characteristic-zero Γ₀(N) function field the Fourier branch above p
has the full j-generated special field as residue field. Its integral elements
are precisely the Fourier quotients with a nonzero reduced denominator. -/
theorem exists_fourier_regularProlongation (N : ℕ) [NeZero N] :
    ∃ R : RegularProlongation A (modularFunctionFieldBar N) (modularFunctionFieldFullC κ N),
      (∀ f : modularFunctionFieldBar N, f ∈ R.integers ↔
        ∃ x y : LaurentSeries A, coeffMap (residue A) y ≠ 0 ∧
          (f : LaurentSeries Qbar) * coeffMap A.subtype y = coeffMap A.subtype x) ∧
      (∀ (f : R.integers) (x y : LaurentSeries A), coeffMap (residue A) y ≠ 0 →
        ((f : modularFunctionFieldBar N) : LaurentSeries Qbar) * coeffMap A.subtype y = coeffMap A.subtype x →
        ((R.residue f : modularFunctionFieldFullC κ N) : LaurentSeries κ) * coeffMap (residue A) y =
          coeffMap (residue A) x) ∧
      ∀ (y : LaurentSeries A) (hy : coeffMap A.subtype y ∈ modularFunctionFieldBar N),
        ∃ hO : (⟨coeffMap A.subtype y, hy⟩ : modularFunctionFieldBar N) ∈ R.integers,
          ((R.residue ⟨_, hO⟩ : modularFunctionFieldFullC κ N) : LaurentSeries κ) = coeffMap (residue A) y := by
  have h := exists_regularProlongation_laurentBaseChange_qExpFunctionFieldC_residue_div
    Qbar A (Gamma0 N) (translation_mem N)
  rwa [qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull N,
    qExpFunctionFieldC_gamma0_eq_fullC_at_residue A p hA N] at h

#print axioms qExpFunctionFieldC_gamma0_eq_fullC_at_residue
#print axioms exists_fourier_regularProlongation

end ModularCurve
