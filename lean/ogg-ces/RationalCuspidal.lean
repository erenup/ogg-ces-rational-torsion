/-
SPDX-License-Identifier: Apache-2.0
-/
import Definitions.Def_ModularCurve_ArithmeticGalois
import Definitions.Def_ModularCurve_FibreModel
import Mathlib.Algebra.Ring.Action.Submonoid

/-!
# Rational and geometric cuspidal classes on the modular Jacobian

The geometric cusps are the poles of the modular function `j`. For a rational
cuspidal divisor the arithmetic Galois action fixes the divisor itself.
-/

noncomputable section

namespace ModularCurve
open AlgebraicCurve

namespace Cuspidal

variable (N : ℕ) [NeZero N]

local notation "Qbar" => AlgebraicClosure ℚ
local notation "D₀" => Divisor.degZero (K := Qbar) (F := modularFunctionFieldBar N)

/-- Galois-fixed points of the geometric modular Jacobian. -/
abbrev rationalPoints := FixedPoints.addSubgroup (Gal(Qbar/ℚ)) (JZero N)

/-- Degree-zero divisors supported on the poles of j. -/
def geometricDivisors : AddSubgroup D₀ where
  carrier := {D | ∀ v : Place Qbar (modularFunctionFieldBar N),
    0 ≤ v.ord (CharPModel.jBar N) → D.val v = 0}
  zero_mem' _ _ := rfl
  add_mem' {D E} hd he v hv := by
    change D.val v + E.val v = 0
    rw [hd v hv, he v hv, add_zero]
  neg_mem' hd v hv := neg_eq_zero.mpr (hd v hv)

/-- Cuspidal divisors fixed by the coefficient Galois action as divisors. -/
def rationalDivisors : AddSubgroup D₀ where
  carrier := {D | D ∈ geometricDivisors N ∧ ∀ σ : Gal(Qbar/ℚ),
    arithmeticGalois (modularFunctionFieldFull N) σ • D.val = D.val}
  zero_mem' := ⟨(geometricDivisors N).zero_mem, fun _ ↦ smul_zero _⟩
  add_mem' {D E} hd he := ⟨(geometricDivisors N).add_mem hd.1 he.1, fun σ ↦ by
    change _ • (D.val + E.val) = D.val + E.val
    rw [smul_add, hd.2 σ, he.2 σ]⟩
  neg_mem' {D} hd := ⟨(geometricDivisors N).neg_mem hd.1, fun σ ↦ by
    change _ • (-D.val) = -D.val
    rw [smul_neg, hd.2 σ]⟩

/-- Rational Jacobian points with a geometric cuspidal divisor representative. -/
def geometricClasses : AddSubgroup (rationalPoints N) :=
  ((geometricDivisors N).map (QuotientAddGroup.mk' _)).comap (rationalPoints N).subtype

/-- Rational Jacobian points with a Galois-invariant cuspidal divisor representative. -/
def rationalClasses : AddSubgroup (rationalPoints N) :=
  ((rationalDivisors N).map (QuotientAddGroup.mk' _)).comap (rationalPoints N).subtype

end Cuspidal

end ModularCurve
