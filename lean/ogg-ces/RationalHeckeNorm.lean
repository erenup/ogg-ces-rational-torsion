/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalHeckeDivisor
import Theorems.Thm_AlgebraicCurve_IsCurveOver_exists_separating_transcendental
import Theorems.Thm_AlgebraicCurve_Place_mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed
import Theorems.Thm_ModularCurve_essFiniteType_modularFunctionFieldBar
import Theorems.Thm_ModularCurve_isCurveOver_modularFunctionFieldBar

/-!
# The geometric function identity for the good Hecke correspondence

The multiplicative Hecke operator is the field norm along the first degeneracy
map of the pullback along the second. Its divisor is the Hecke transform of
the original divisor. This gives the function identity used in the proof of
the Hecke relation when the correction divisor transforms by the Hecke scalar.
-/

noncomputable section

namespace ModularCurve

open AlgebraicCurve

variable (N : ℕ) [NeZero N] (p : Nat.Primes)

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Fbar" => modularFunctionFieldBar N

/-- The multiplicative Hecke operator on the geometric modular function field. -/
def primeHeckeNorm (f : Fbar) : Fbar :=
  haveI : Fact (p : ℕ).Prime := ⟨p.property⟩
  letI := algebraAlong (heckeAlphaBar Qbar N p.val)
  Algebra.norm Fbar (heckeBetaBar Qbar N p.val f)

theorem primeHeckeNorm_ne_zero {f : Fbar} (hf : f ≠ 0) : primeHeckeNorm N p f ≠ 0 := by
  have : Fact (p : ℕ).Prime := ⟨p.property⟩
  let := algebraAlong (heckeAlphaBar Qbar N p.val)
  have hβ : heckeBetaBar Qbar N p.val f ≠ 0 := (map_ne_zero _).mpr hf
  exact ((isUnit_iff_ne_zero.mpr hβ).map (Algebra.norm Fbar)).ne_zero

/-- At each place, the norm formula computes the Hecke transform of a principal divisor. -/
theorem primeHeckeDivisor_apply_eq_ord {f : Fbar} (hf : f ≠ 0) {C : Divisor Qbar Fbar}
    (hC : ∀ v, C v = v.ord f) (v : Place Qbar Fbar) :
    primeHeckeDivisor N p C v = v.ord (primeHeckeNorm N p f) := by
  have : Fact (p : ℕ).Prime := ⟨p.property⟩
  obtain ⟨ha, hb, hp, hfin, _, hnorm⟩ := heckeInputsAlong_of_prime Qbar N p.val
  have hpull (w : Place Qbar (modularFunctionFieldBar (N * p.val))) :
      Divisor.pullbackAlong (heckeBetaBar Qbar N p.val) hb C w =
        w.ord (heckeBetaBar Qbar N p.val f) := by
    let := algebraAlong (heckeBetaBar Qbar N p.val)
    have := isScalarTower_along (heckeBetaBar Qbar N p.val)
    have := isIntegral_along (heckeBetaBar Qbar N p.val) hb
    exact Divisor.pullback_apply_eq_ord hC w
  let := algebraAlong (heckeAlphaBar Qbar N p.val)
  have := isScalarTower_along (heckeAlphaBar Qbar N p.val)
  have := isIntegral_along (heckeAlphaBar Qbar N p.val) ha
  have : Module.Finite Fbar (modularFunctionFieldBar (N * p.val)) := hfin
  exact hnorm _ ((map_ne_zero _).mpr hf) _ hpull v

/-- The geometric Hecke norm identity for a divisor of the form `m • D + E`.
The class of `D` is rational and odd-primary, and the correction divisor `E`
transforms by the good Hecke scalar. The witnesses belong to the geometric
function field and its constant field. -/
theorem exists_primeHeckeNorm_eq_mul_pow_of_fixed_primary {ℓ : ℕ} (hℓ : ℓ.Prime)
    (odd : 2 < ℓ) (hpN : ¬ (p : ℕ) ∣ N) (D : Divisor.degZero (K := Qbar) (F := Fbar))
    (a : ℕ) (kill : ℓ ^ a • Pic0.mk D = 0)
    (fixed : ∀ σ : Gal(Qbar/ℚ), σ • (Pic0.mk D : JZero N) = Pic0.mk D)
    (m : ℕ) (E : Divisor Qbar Fbar) (hE : primeHeckeDivisor N p E = (p.val + 1) • E)
    {f : Fbar} (hf : f ≠ 0) (hdiv : ∀ v, (m • D.val + E) v = v.ord f) :
    ∃ g : Fbar, g ≠ 0 ∧ (∀ v, (primeHeckeDivisor N p D.val - (p.val + 1) • D.val) v = v.ord g) ∧
      ∃ c : Qbar, c ≠ 0 ∧
        primeHeckeNorm N p f = algebraMap Qbar Fbar c * (f ^ (p.val + 1) * g ^ m) := by
  obtain ⟨g, hg, hdivg⟩ := hecke_sub_smul_isPrincipal_of_fixed_primary N p hℓ odd hpN D a kill fixed
  refine ⟨g, hg, hdivg, ?_⟩
  let U := f ^ (p.val + 1) * g ^ m
  have hU : U ≠ 0 := mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hg)
  have hn := primeHeckeNorm_ne_zero N p hf
  have hquot (v : Place Qbar Fbar) : v.ord (primeHeckeNorm N p f / U) = 0 := by
    have hT := primeHeckeDivisor_apply_eq_ord N p hf hdiv v
    rw [map_add, map_nsmul, hE] at hT
    have hF := hdiv v
    have hG := hdivg v
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul] at hT hF hG
    have ord_pow (x : Fbar) (n : ℕ) : v.ord (x ^ n) = (n : ℤ) * v.ord x := by
      simpa only [zpow_natCast] using v.ord_zpow x (n : ℤ)
    rw [div_eq_mul_inv, v.ord_mul hn (inv_ne_zero hU), v.ord_inv, ← hT]
    dsimp only [U]
    rw [v.ord_mul (pow_ne_zero _ hf) (pow_ne_zero _ hg), ord_pow, ord_pow, ← hF, ← hG]
    ring
  let := isCurveOver_modularFunctionFieldBar N
  let := essFiniteType_modularFunctionFieldBar N
  obtain ⟨t, ht, hfinite, _⟩ := IsCurveOver.exists_separating_transcendental (K := Qbar) (F := Fbar)
  obtain ⟨c, hc⟩ := Place.mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed t ht hquot
  refine ⟨c, ?_, (div_eq_iff hU).mp hc.symm⟩
  rintro rfl
  exact div_ne_zero hn hU (hc.symm.trans (map_zero _))

#print axioms exists_primeHeckeNorm_eq_mul_pow_of_fixed_primary

end ModularCurve
