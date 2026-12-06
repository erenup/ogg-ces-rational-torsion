/-
SPDX-License-Identifier: Apache-2.0
-/
import FourierScalarExtension
import RationalTorsionPatterns
import Theorems.Thm_AlgebraicCurve_Place_exists_toValuationSubring_eq_comap_of_ne_top
import Theorems.Thm_ModularCurve_coeffMap_mem_laurentBaseChange_of_ringHom

/-!
# Orders of the torsion representative after extension of constants

The order at a place after extension is either zero on the source field or an
integer multiple of the order at a source place. Applying this to the Fourier
function representing a rational torsion class gives simultaneous divisibility
at every place of the scalar-extended modular curve.
-/

noncomputable section

open scoped TensorProduct
open AlgebraicCurve

namespace AlgebraicCurve.Place

set_option maxHeartbeats 650000 in
/-- Divisibility at all source places is preserved by any embedding on which
the constants have no poles. This includes places trivial on the source. -/
theorem dvd_ord_map_of_forall {k F l E : Type*} [Field k] [Field F] [Field l] [Field E]
    [Algebra k F] [Algebra l E] (ι : F →+* E) (w : Place l E)
    (constants : ∀ c : k, ι (algebraMap k F c) ∈ w.toValuationSubring)
    (m : ℤ) (f : F) (orders : ∀ v : Place k F, m ∣ v.ord f) : m ∣ w.ord (ι f) := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases trivialOnSource : w.toValuationSubring.comap ι = ⊤
  · let j : F →+* w.toValuationSubring := ι.codRestrict _ fun a => by
      change a ∈ w.toValuationSubring.comap ι
      rw [trivialOnSource]
      exact ValuationSubring.mem_top a
    have zero : w.ord (ι f) = 0 := w.ord_coe_unit (Units.map j.toMonoidHom (Units.mk0 f hf))
    rw [zero]
    exact dvd_zero _
  obtain ⟨v, hv⟩ := exists_toValuationSubring_eq_comap_of_ne_top ι w constants trivialOnSource
  let j : v.toValuationSubring →+* w.toValuationSubring :=
    (ι.comp v.toValuationSubring.subtype).codRestrict _ fun a => by
      change (a : F) ∈ w.toValuationSubring.comap ι
      rw [← hv]
      exact a.property
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, decomp⟩ := v.exists_unit_mul_zpow hf hπ
  have unitOrder : w.ord (ι ((u : v.toValuationSubring) : F)) = 0 :=
    w.ord_coe_unit (Units.map j.toMonoidHom u)
  have hu : ((u : v.toValuationSubring) : F) ≠ 0 := by simp
  have hπF : (π : F) ≠ 0 := by simpa using hπ.ne_zero
  have expansion := congrArg ι decomp
  rw [map_mul, map_zpow₀] at expansion
  calc
    m ∣ v.ord f * w.ord (ι (π : F)) := dvd_mul_of_dvd_left (orders v) _
    _ = w.ord (ι f) := by
      conv_rhs => rw [expansion, w.ord_mul ((map_ne_zero ι).mpr hu)
        (zpow_ne_zero _ ((map_ne_zero ι).mpr hπF)), unitOrder, zero_add, w.ord_zpow]

end AlgebraicCurve.Place

namespace OggCES.J0.RationalFourier

open IntegralFourier ModularCurve
local notation "Qbar" => AlgebraicClosure ℚ

/-- Extend geometric coefficients along a chosen embedding of the algebraic
closure of the rationals in the new field of constants. -/
def geometricScalarHom {L : Type*} [Field L] [Algebra ℚ L] (i : Qbar →+* L)
    (N : ℕ) [NeZero N] : modularFunctionFieldBar N →+* modularFunctionFieldFullC L N :=
  ((coeffMap i).comp (modularFunctionFieldBar N).val.toRingHom).codRestrict _ fun x =>
    laurentBaseChange_modularFunctionFieldFull_eq_modularFunctionFieldFullC L N ▸
      coeffMap_mem_laurentBaseChange_of_ringHom i (modularFunctionFieldFull N) x.property

theorem geometricScalarHom_algebraMap {L : Type*} [Field L] [Algebra ℚ L] (i : Qbar →+* L)
    (N : ℕ) [NeZero N] (c : Qbar) :
    geometricScalarHom i N (algebraMap _ _ c) = algebraMap L _ (i c) := by
  apply Subtype.ext
  change coeffMap i (algebraMap Qbar (LaurentSeries Qbar) c) =
    algebraMap L (LaurentSeries L) (i c)
  rw [algebraMap_laurentSeries_eq_single, algebraMap_laurentSeries_eq_single, coeffMap_single]

theorem geometricScalarHom_geometric {L : Type*} [Field L] [Algebra ℚ L] (i : Qbar →+* L)
    (N : ℕ) [NeZero N] (f : jField N) :
    geometricScalarHom i N (geometric N f) = scalarExtensionEquiv L N
      (algebraMap _ _ ((1 : L) ⊗ₜ[ℚ] fieldEquiv N f)) := by
  apply Subtype.ext
  change coeffMap i (coeffEmb Qbar (laurent f.val)) = _
  rw [scalarExtensionEquiv_fourier, coeffEmb, coeffMap_coeffMap]
  exact coeffMap_congr (Subsingleton.elim _ _) _

/-- A single function representing a rational primary point has the level
pattern of the paper and divisible orders at every place after every
algebraically closed extension of constants, including each `ℂ_[p]`. -/
theorem exists_pattern_and_geometric_orders_of_primary (N : ℕ) [NeZero N] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (odd : 2 < ℓ) (x : JZero N)
    (fixed : ∀ σ : Gal(Qbar/ℚ), σ • x = x) (a : ℕ) (kill : ℓ ^ a • x = 0) :
    letI : Fact ℓ.Prime := ⟨hℓ⟩
    ∃ D : Divisor.degZero (K := Qbar) (F := modularFunctionFieldBar N),
      Pic0.mk D = x ∧
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois (modularFunctionFieldFull N) σ • D.val = D.val) ∧
      ∃ f : (jField N)ˣ,
        (∀ v : Place Qbar (modularFunctionFieldBar N), (ℓ ^ a • D.val) v = v.ord (geometric N f.val)) ∧
        (∀ n > 0, fourierPattern ℓ N (Additive.ofMul f) n =
          fourierPattern ℓ N (Additive.ofMul f) (levelPart N n)) ∧
        ∀ (L : Type*) [Field L] [Algebra ℚ L] [IsAlgClosed L]
          (w : Place L (modularFunctionFieldFullC L N)),
          (ℓ : ℤ) ^ a ∣ w.ord (scalarExtensionEquiv L N
            (algebraMap _ _ ((1 : L) ⊗ₜ[ℚ] fieldEquiv N f.val))) := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨D, hD, fixedD, f, divf, pattern⟩ :=
    exists_levelPart_pattern_of_primary_point N hℓ odd x fixed a kill
  refine ⟨D, hD, fixedD, f, divf, pattern, ?_⟩
  intro L _ _ _ w
  let i : Qbar →ₐ[ℚ] L := IsAlgClosed.lift
  rw [← geometricScalarHom_geometric i.toRingHom]
  apply w.dvd_ord_map_of_forall (k := Qbar)
  · intro c
    rw [geometricScalarHom_algebraMap]
    exact w.algebraMap_mem' (i c)
  · intro v
    rw [← divf v, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    exact dvd_mul_right _ _

end OggCES.J0.RationalFourier
