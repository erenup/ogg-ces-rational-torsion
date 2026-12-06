/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalTorsionFunctions
import P2M.Sol.S_ModularCurve_exists_inertiaStable_degZero_pic0Mk_eq

/-!
# Rational functions attached to a rational primary torsion point

A Galois-fixed divisor class on the modular Jacobian has a Galois-fixed
divisor representative. One rational function cuts out its torsion multiple
and satisfies the multiplicative Hecke identity at every good prime.
-/

noncomputable section

namespace ModularCurve

open AlgebraicCurve

variable (N : ℕ) [NeZero N]

local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀

open P2MW.S_ModularCurve_exists_inertiaStable_degZero_pic0Mk_eq.ModularCurve.GaloisDescent in
/-- A divisor class on the modular Jacobian fixed by a subgroup of the rational
Galois group has a degree-zero representative fixed by the same subgroup. -/
theorem exists_fixed_divisor_representative_of_fixed_class
    (I : Subgroup Gal(Qbar/ℚ)) (x : JZero N) (hx : ∀ σ ∈ I, σ • x = x) :
    ∃ D : Divisor.degZero (K := Qbar) (F := Fbar),
      (∀ σ ∈ I, arithmeticGalois F₀ σ • D.val = D.val) ∧ Pic0.mk D = x := by
  let := hasPrincipalDivisors_modularFunctionFieldBar_unconditional N
  obtain ⟨t, ht, hfin⟩ := exists_transcendental_finiteDimensional_modularFunctionFieldBar N
  let := hfin
  have consts : ConstantsData N :=
    ⟨fun {_} h => Place.mem_range_algebraMap_of_forall_ord_eq_zero t ht h⟩
  have stabilizers : OpenStabilisers N :=
    ⟨MWFL.exists_finiteDimensional_fixingSubgroup_smul_eq_place N⟩
  exact exists_smul_eq_and_mk_eq N consts stabilizers I x hx

/-- A rational primary torsion point has a rational divisor representative and a
single rational function for its torsion multiple. All good-prime Hecke
identities hold for this same function, including at the torsion prime when good. -/
theorem exists_rational_functions_of_primary_point {ℓ : ℕ} (hℓ : ℓ.Prime) (odd : 2 < ℓ)
    (x : JZero N) (fixed : ∀ σ : Gal(Qbar/ℚ), σ • x = x) (a : ℕ) (kill : ℓ ^ a • x = 0) :
    ∃ D : Divisor.degZero (K := Qbar) (F := Fbar),
      Pic0.mk D = x ∧ (∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val) ∧
      ∃ f : F₀, f ≠ 0 ∧ (∀ v : Place Qbar Fbar, (ℓ ^ a • D.val) v = v.ord (ι f)) ∧
        ∀ (p : Nat.Primes), ¬ p.val ∣ N →
          ∃ g : F₀, g ≠ 0 ∧
            (∀ v : Place Qbar Fbar,
              (primeHeckeDivisor N p D.val - (p.val + 1) • D.val) v = v.ord (ι g)) ∧
            ∃ c : ℚ, c ≠ 0 ∧ primeHeckeNorm N p (ι f) =
              algebraMap ℚ Fbar c * ((ι f) ^ (p.val + 1) * (ι g) ^ (ℓ ^ a)) := by
  obtain ⟨D, hD, hDx⟩ := exists_fixed_divisor_representative_of_fixed_class N ⊤ x
    (fun σ _ => fixed σ)
  have hfix (σ : Gal(Qbar/ℚ)) := hD σ (Subgroup.mem_top σ)
  exact ⟨D, hDx, hfix, exists_rational_functions_of_primary_divisor N hℓ odd D hfix a (hDx ▸ kill)⟩

#print axioms exists_fixed_divisor_representative_of_fixed_class
#print axioms exists_rational_functions_of_primary_point

end ModularCurve
