/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalHeckeAtChar
import Theorems.Thm_ModularCurve_heckeInputsAlong_of_prime

/-!
# The principal divisor in the good Hecke step

If the class of a degree-zero divisor is rational and has odd prime-power order,
the difference between its good Hecke transform and its scalar multiple is principal
in the geometric modular function field.
-/

noncomputable section

namespace ModularCurve

open AlgebraicCurve

variable (N : ℕ) [NeZero N] (p : Nat.Primes)

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Fbar" => modularFunctionFieldBar N

/-- Pull back and push forward divisors using the two geometric degeneracy maps. -/
def primeHeckeDivisor : Divisor Qbar Fbar →+ Divisor Qbar Fbar :=
  haveI : Fact (p : ℕ).Prime := ⟨p.property⟩
  let h := heckeInputsAlong_of_prime Qbar N (p : ℕ)
  haveI := h.snd.snd.fst
  heckeDivBar h.fst h.snd.fst

/-- The Hecke difference of the divisor itself is principal, including the case
where the residue characteristic equals the odd torsion prime. -/
theorem hecke_sub_smul_isPrincipal_of_fixed_primary {ℓ : ℕ} (hℓ : ℓ.Prime)
    (odd : 2 < ℓ) (hpN : ¬ (p : ℕ) ∣ N) (D : Divisor.degZero (K := Qbar) (F := Fbar))
    (a : ℕ) (kill : ℓ ^ a • Pic0.mk D = 0)
    (fixed : ∀ σ : Gal(Qbar/ℚ), σ • (Pic0.mk D : JZero N) = Pic0.mk D) :
    Divisor.IsPrincipal (primeHeckeDivisor N p D.val - ((p : ℕ) + 1) • D.val) := by
  have : Fact (p : ℕ).Prime := ⟨p.property⟩
  obtain ⟨ha, hb, hp, hf, hfi, hnm⟩ := heckeInputsAlong_of_prime Qbar N (p : ℕ)
  let E := Pic0.degZeroCorrespondence (heckeBetaBar Qbar N p.val)
    (heckeAlphaBar Qbar N p.val) hb ha hfi D
  have scalar := heckeOperatorBar_galois_fixed_primary N p hℓ odd hpN (Pic0.mk D) a kill fixed
  rw [heckeOperatorBar_apply, heckeOperatorAlong_eq ha hb hfi hf hnm] at scalar
  change Pic0.mk E = ((p : ℕ) + 1) • Pic0.mk D at scalar
  change E - ((p : ℕ) + 1) • D ∈ Divisor.principal.addSubgroupOf Divisor.degZero
  apply (QuotientAddGroup.eq_zero_iff _).mp
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul]
  exact sub_eq_zero.mpr scalar

#print axioms hecke_sub_smul_isPrincipal_of_fixed_primary

end ModularCurve
