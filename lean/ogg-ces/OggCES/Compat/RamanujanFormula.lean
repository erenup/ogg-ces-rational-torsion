/-
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Derivative
import P2M.Sol.S_EisensteinSeries_ramanujan_system_qExpansion_int

/-!
# Ramanujan's formulas for derivatives of Eisenstein series

We prove Ramanujan's formulas for derivatives of the normalised Eisenstein series `E₂`, `E₄`,
`E₆`, in terms of the Serre derivative `∂ₖ = D - (k / 12) E₂` and the normalized derivative
`D = (2πi)⁻¹ d/dz`:

- `Derivative.serreDerivative_E₂` : `∂₁ E₂ = -E₄ / 12`
- `Derivative.serreDerivative_E₄` : `∂₄ E₄ = -E₆ / 3`
- `Derivative.serreDerivative_E₆` : `∂₆ E₆ = -E₄² / 2`
- `Derivative.normalizedDerivOfComplex_E₂` : `D E₂ = (E₂² - E₄) / 12`
- `Derivative.normalizedDerivOfComplex_E₄` : `D E₄ = (E₂ E₄ - E₆) / 3`
- `Derivative.normalizedDerivOfComplex_E₆` : `D E₆ = (E₂ E₆ - E₄²) / 2`

## Proof Strategy

Proof uses dimension formula of modular forms of level 1, and the (Serre derivative) identities
are obtained by showing that the limit of both sides at `i∞` agree.
-/

noncomputable section

namespace Derivative

open UpperHalfPlane ModularForm EisensteinSeries
open P2MW.S_EisensteinSeries_ramanujan_system_qExpansion_int.EisensteinSeries.RamanujanSystemInt

private theorem value_eq_zero_of_IsQS {a : ℕ → ℂ} {f : ℍ → ℂ} (h : IsQS a f)
    (ha : ∀ n, a n = 0) (z : ℍ) : f z = 0 := by
  have hs := h z
  simp only [ha, zero_mul] at hs
  exact hs.unique hasSum_zero

theorem normalizedDerivOfComplex_E₄ :
    D E₄ = (3⁻¹ : ℂ) • (E2 * E₄ - E₆) := by
  funext z
  have h := value_eq_zero_of_IsQS
    (((isQS_E4.theta polyGrowth_e4c).const_mul 3).sub
      ((isQS_E2.mul polyGrowth_e2c polyGrowth_e4c isQS_E4).sub isQS_E6)) identity_B z
  change 3 * D E₄ z - (E2 z * E₄ z - E₆ z) = 0 at h
  change D E₄ z = (3:ℂ)⁻¹ * (E2 z * E₄ z - E₆ z)
  linear_combination h/3

theorem normalizedDerivOfComplex_E₆ :
    D E₆ = (2⁻¹ : ℂ) • (E2 * E₆ - E₄ ^ 2) := by
  funext z
  have h := value_eq_zero_of_IsQS
    (((isQS_E6.theta polyGrowth_e6c).const_mul 2).sub
      ((isQS_E2.mul polyGrowth_e2c polyGrowth_e6c isQS_E6).sub
        (isQS_E4.mul polyGrowth_e4c polyGrowth_e4c isQS_E4))) identity_C z
  change 2 * D E₆ z - (E2 z * E₆ z - E₄ z * E₄ z) = 0 at h
  change D E₆ z = (2:ℂ)⁻¹ * (E2 z * E₆ z - E₄ z ^ 2)
  linear_combination h/2

theorem normalizedDerivOfComplex_discriminant :
    D ModularForm.discriminant = E2 * ModularForm.discriminant := by
  have e : ModularForm.discriminant =
      ((1728 : ℂ)⁻¹) • ((⇑E₄ : ℍ → ℂ)^3 - (⇑E₆ : ℍ → ℂ)^2) := by
    funext z
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    change _ = (1728:ℂ)⁻¹ * (E₄ z ^ 3 - E₆ z ^ 2)
    ring
  rw [e, normalizedDerivOfComplex_smul _ _ ((mdiff_E4.pow 3).sub (mdiff_E6.pow 2)),
    normalizedDerivOfComplex_sub _ _ (mdiff_E4.pow 3) (mdiff_E6.pow 2),
    normalizedDerivOfComplex_pow _ _ mdiff_E4, normalizedDerivOfComplex_pow _ _ mdiff_E6,
    normalizedDerivOfComplex_E₄, normalizedDerivOfComplex_E₆]
  ext z
  simp
  ring

end Derivative
