/-
SPDX-License-Identifier: Apache-2.0
-/
import FourierGeometricOrders
import Mathlib.NumberTheory.Padics.Complex

/-!
# Divisors of translated Fourier quotients on a common field

The two maps on functions are the ordinary embedding and substitution
`q ↦ ζ * q`. Both live in one subfield of the Laurent series field. Divisible
orders pull back along both maps and subtract in the quotient.
-/

noncomputable section

open scoped TensorProduct
open AlgebraicCurve ModularCurve

namespace OggCES.J0.RationalFourier

open IntegralFourier

variable {L : Type*} [Field L]

/-- The compositum of a Fourier subfield and its image under a change of parameter. -/
def translatedField (A : IntermediateField L (LaurentSeries L)) (ζ : Lˣ) :
    IntermediateField L (LaurentSeries L) :=
  A ⊔ IntermediateField.adjoin L (qTwist ζ '' (A : Set (LaurentSeries L)))

private def translateInclusion (A : IntermediateField L (LaurentSeries L)) (ζ : Lˣ) :
    A →ₐ[L] translatedField A ζ where
  __ := ((qTwist ζ).comp A.val.toRingHom).codRestrict _ fun f =>
    (show IntermediateField.adjoin L _ ≤ translatedField A ζ from le_sup_right)
      (IntermediateField.subset_adjoin L _ ⟨f.val, f.property, rfl⟩)
  commutes' c := by
    apply Subtype.ext
    change qTwist ζ (algebraMap L (LaurentSeries L) c) = algebraMap L (LaurentSeries L) c
    rw [algebraMap_laurentSeries_eq_single, qTwist_single]
    simp

private def levelInclusion (A : IntermediateField L (LaurentSeries L)) (ζ : Lˣ) :
    A →ₐ[L] translatedField A ζ :=
  IntermediateField.inclusion le_sup_left

/-- The quotient of a function at `ζ * q` and at `q`, in the common field. -/
def translateQuotient (A : IntermediateField L (LaurentSeries L)) (ζ : Lˣ) (f : A) :
    translatedField A ζ :=
  translateInclusion A ζ f / levelInclusion A ζ f

@[simp] theorem coe_translateQuotient (A : IntermediateField L (LaurentSeries L))
    (ζ : Lˣ) (f : A) : (translateQuotient A ζ f : LaurentSeries L) =
      qTwist ζ (f : LaurentSeries L) / f.val := rfl

private theorem dvd_ord_div_of_maps {F E : Type*} [Field F] [Field E] [Algebra L F] [Algebra L E]
    (i j : F →ₐ[L] E) (m : ℤ) (f : F) (orders : ∀ v : Place L F, m ∣ v.ord f)
    (w : Place L E) : m ∣ w.ord (i f / j f) := by
  by_cases hf : f = 0
  · simp [hf]
  have mapped (g : F →ₐ[L] E) : m ∣ w.ord (g f) :=
    w.dvd_ord_map_of_forall g.toRingHom (k := L) (fun c => by
      change g (algebraMap L F c) ∈ _
      rw [AlgHom.commutes]
      exact w.algebraMap_mem' c) m f orders
  rw [div_eq_mul_inv, w.ord_mul ((map_ne_zero i).mpr hf)
    (inv_ne_zero ((map_ne_zero j).mpr hf)), w.ord_inv]
  exact dvd_add (mapped i) (dvd_neg.mpr (mapped j))

/-- A quotient at the two parameters has divisible order at every place of
the compositum when the original function has divisible divisor. -/
theorem dvd_ord_translateQuotient (A : IntermediateField L (LaurentSeries L)) (ζ : Lˣ)
    (m : ℤ) (f : A) (orders : ∀ v : Place L A, m ∣ v.ord f)
    (w : Place L (translatedField A ζ)) : m ∣ w.ord (translateQuotient A ζ f) :=
  dvd_ord_div_of_maps (translateInclusion A ζ) (levelInclusion A ζ) m f orders w

variable (N : ℕ) [NeZero N]

local notation "Qbar" => AlgebraicClosure ℚ

/-- One rational Fourier function represents the given primary point and
works for every prime `p`, every unit of `ℂ_[p]`, and every place of the
common field containing the original and translated expansions. -/
theorem exists_padic_translate_orders_of_primary {ℓ : ℕ} (hℓ : ℓ.Prime) (odd : 2 < ℓ)
    (x : JZero N) (fixed : ∀ σ : Gal(Qbar/ℚ), σ • x = x) (a : ℕ) (kill : ℓ ^ a • x = 0) :
    ∃ D : Divisor.degZero (K := Qbar) (F := modularFunctionFieldBar N), Pic0.mk D = x ∧
      ∃ f : (jField N)ˣ,
        (∀ v : Place Qbar (modularFunctionFieldBar N), (ℓ ^ a • D.val) v = v.ord (geometric N f.val)) ∧
        ∀ (p : ℕ) [Fact p.Prime] (ζ : ℂ_[p]ˣ) (w : Place ℂ_[p] (translatedField (modularFunctionFieldFullC ℂ_[p] N) ζ)),
          (ℓ : ℤ) ^ a ∣ w.ord (translateQuotient _ ζ (scalarExtensionEquiv ℂ_[p] N
            (algebraMap _ _ ((1 : ℂ_[p]) ⊗ₜ[ℚ] fieldEquiv N f.val)))) := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨D, hD, _, f, divf, _, orders⟩ :=
    exists_pattern_and_geometric_orders_of_primary N hℓ odd x fixed a kill
  exact ⟨D, hD, f, divf, fun p _ ζ w => dvd_ord_translateQuotient _ ζ _ _ (orders ℂ_[p]) w⟩

end OggCES.J0.RationalFourier
