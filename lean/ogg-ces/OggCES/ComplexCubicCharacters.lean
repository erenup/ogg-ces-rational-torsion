import OggCES.GammaZeroThreeCharacters
import OggCES.TranslatedClearingForm
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! # The complex cubic character groups

Use the primitive root exp(2πi/3) to transport the exponent
classification to the actual complex roots of unity. -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open CongruenceSubgroup ModularGroup RationalTranslation
open scoped MatrixGroups

private def omegaUnit : ℂˣ := (phase_primitive (r := 3) (by decide)).toRootsOfUnity.val

private theorem primitive_omegaUnit : IsPrimitiveRoot omegaUnit 3 := by
  apply IsPrimitiveRoot.coe_units_iff.mp
  change IsPrimitiveRoot (((phase_primitive (r := 3) (by decide)).toRootsOfUnity.val : ℂˣ) : ℂ) 3
  rw [IsPrimitiveRoot.val_toRootsOfUnity_coe]
  exact phase_primitive (by decide)

/-- Send the exponent one to exp(2πi/3). -/
def exponentRoot : Exponents ≃* rootsOfUnity 3 ℂ :=
  (AddEquiv.toMultiplicativeLeft primitive_omegaUnit.zmodEquivZPowers).trans
    (MulEquiv.subgroupCongr primitive_omegaUnit.zpowers_eq)

/-- The scalar attached to an exponent, as a complex unit. -/
def phaseUnit : Exponents →* ℂˣ :=
  (rootsOfUnity 3 ℂ).subtype.comp exponentRoot.toMonoidHom

theorem phaseUnit_generator :
    (phaseUnit (Multiplicative.ofAdd (1 : ZMod 3)) : ℂ) = phase 3 := by
  change (((primitive_omegaUnit.zmodEquivZPowers ((1 : ℕ) : ZMod 3)).toMul.val : ℂˣ) : ℂ) = phase 3
  rw [primitive_omegaUnit.zmodEquivZPowers_apply_coe_nat]
  change ((omegaUnit ^ (1 : ℕ) : ℂˣ) : ℂ) = phase 3
  rw [pow_one]
  exact IsPrimitiveRoot.val_toRootsOfUnity_coe _

theorem phaseUnit_inverse_generator :
    (phaseUnit (Multiplicative.ofAdd (-1 : ZMod 3)) : ℂ) = (phase 3)⁻¹ := by
  rw [show Multiplicative.ofAdd (-1 : ZMod 3) = (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ from rfl,
    map_inv, Units.val_inv_eq_inv_val, phaseUnit_generator]

/-- Exactly three complex cubic characters occur on SL₂(ℤ). -/
theorem modular_complex_card : Nat.card (SL(2, ℤ) →* rootsOfUnity 3 ℂ) = 3 := by
  rw [Nat.card_congr (exponentRoot.symm.monoidHomCongrRight.toEquiv.trans modularEquiv), Nat.card_zmod]

/-- Exactly nine complex cubic characters occur on Γ₀(3). -/
theorem gammaZeroThree_complex_card : Nat.card (Gamma0 3 →* rootsOfUnity 3 ℂ) = 9 := by
  rw [Nat.card_congr (exponentRoot.symm.monoidHomCongrRight.toEquiv.trans gammaZeroThreeEquiv),
    Nat.card_prod, Nat.card_zmod]

theorem modular_complex_trivial_on_principal (χ : SL(2, ℤ) →* rootsOfUnity 3 ℂ)
    {g : SL(2, ℤ)} (hg : g ∈ Gamma 3) : χ g = 1 := by
  apply exponentRoot.symm.injective
  rw [map_one]
  exact modular_trivial_on_principal (exponentRoot.symm.toMonoidHom.comp χ) hg

theorem gammaZeroThree_complex_trivial_on_principal (χ : Gamma0 3 →* rootsOfUnity 3 ℂ)
    (g : Gamma0 3) (hg : g.val ∈ Gamma 9) : χ g = 1 := by
  apply exponentRoot.symm.injective
  rw [map_one]
  exact gammaZeroThree_trivial_on_principal (exponentRoot.symm.toMonoidHom.comp χ) g hg

end OggCES.J0.CubicCharacter
