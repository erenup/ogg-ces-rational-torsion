/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalHeckeDescent

/-!
# Functions attached to a rational torsion divisor

One rational function cuts out the torsion multiple. Its multiplicative
Hecke identities at every good prime have rational witnesses.
-/

noncomputable section

namespace ModularCurve

open AlgebraicCurve

variable (N : ℕ) [NeZero N]

local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀

/-- A rational degree-zero divisor whose class has odd prime-power order admits
a single rational function, independent of the good prime, for all its Hecke
identities. Orders in both divisor identities are computed at every geometric place. -/
theorem exists_rational_functions_of_primary_divisor {ℓ : ℕ} (hℓ : ℓ.Prime) (odd : 2 < ℓ)
    (D : Divisor.degZero (K := Qbar) (F := Fbar))
    (hD : ∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val)
    (a : ℕ) (kill : ℓ ^ a • Pic0.mk D = 0) :
    ∃ f : F₀, f ≠ 0 ∧ (∀ v : Place Qbar Fbar, (ℓ ^ a • D.val) v = v.ord (ι f)) ∧
      ∀ (p : Nat.Primes), ¬ p.val ∣ N →
        ∃ g : F₀, g ≠ 0 ∧
          (∀ v : Place Qbar Fbar,
            (primeHeckeDivisor N p D.val - (p.val + 1) • D.val) v = v.ord (ι g)) ∧
          ∃ c : ℚ, c ≠ 0 ∧ primeHeckeNorm N p (ι f) =
            algebraMap ℚ Fbar c * ((ι f) ^ (p.val + 1) * (ι g) ^ (ℓ ^ a)) := by
  have principal : Divisor.IsPrincipal (ℓ ^ a • D.val) := by
    change (ℓ ^ a • D) ∈ Divisor.principal.addSubgroupOf Divisor.degZero
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [QuotientAddGroup.mk_nsmul]
    exact kill
  have invariant (σ : Gal(Qbar/ℚ)) : arithmeticGalois F₀ σ • (ℓ ^ a • D.val) = ℓ ^ a • D.val := by
    rw [smul_comm, hD]
  obtain ⟨f, hf, divf⟩ := exists_rational_function_of_fixed_principal N _ principal invariant
  refine ⟨f, hf, divf, fun p hp => ?_⟩
  exact exists_rational_primeHeckeNorm_eq_mul_pow N p hℓ odd hp D hD a kill (ℓ ^ a) 0
    (by rw [map_zero, smul_zero]) hf (by simpa only [add_zero] using divf)

#print axioms exists_rational_functions_of_primary_divisor

end ModularCurve
