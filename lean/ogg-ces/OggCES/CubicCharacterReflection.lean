import OggCES.GammaZeroThreeCharacters
import OggCES.ReflectedFourierForms

/-! # Reflection on characters of the two integral modular groups

The coefficient-conjugation matrix involution in the Fourier tower
inverts all the generators used in the cubic kernel lemma. -/

namespace OggCES.J0.CubicCharacter

open Matrix ModularGroup CongruenceSubgroup ReflectedFourier
open scoped MatrixGroups

/-- The same integral reflection restricts to each Γ₀(M). -/
def reflectGammaZero (M : ℕ) : Gamma0 M →* Gamma0 M where
  toFun g := ⟨conjugateMatrix g.val, by
    change ((-(g.val 1 0) : ℤ) : ZMod M) = 0
    rw [Int.cast_neg, Gamma0_mem.mp g.property, neg_zero]⟩
  map_one' := Subtype.ext (map_one conjugateMatrix)
  map_mul' g h := Subtype.ext (map_mul conjugateMatrix g.val h.val)

private theorem reflect_S : conjugateMatrix S = S⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem reflect_T : conjugateMatrix T = T⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Every abelian-valued character of the modular group is inverted
by conjugation with diag(−1,1). -/
theorem modular_reflection {A : Type*} [CommGroup A] (χ : SL(2, ℤ) →* A) :
    χ.comp conjugateMatrix = χ⁻¹ := by
  apply MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators
  rintro g (rfl | hg)
  · change χ (conjugateMatrix S) = (χ S)⁻¹
    rw [reflect_S, map_inv]
  · obtain rfl := Set.mem_singleton_iff.mp hg
    change χ (conjugateMatrix T) = (χ T)⁻¹
    rw [reflect_T, map_inv]

private theorem reflect_lower_three : reflectGammaZero 3 (lowerGenerator 3) = (lowerGenerator 3)⁻¹ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem reflect_negative_three : reflectGammaZero 3 (negativeId 3) = (negativeId 3)⁻¹ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Reflection also inverts every abelian-valued character of Γ₀(3). -/
theorem gammaZeroThree_reflection {A : Type*} [CommGroup A] (χ : Gamma0 3 →* A) :
    χ.comp (reflectGammaZero 3) = χ⁻¹ := by
  apply MonoidHom.eq_of_eqOn_dense gammaZeroThree_generators
  rintro g (rfl | rfl | hg)
  · change χ (reflectGammaZero 3 (translation 3)) = (χ (translation 3))⁻¹
    rw [show reflectGammaZero 3 (translation 3) = (translation 3)⁻¹ from Subtype.ext reflect_T, map_inv]
  · change χ (reflectGammaZero 3 (lowerGenerator 3)) = (χ (lowerGenerator 3))⁻¹
    rw [reflect_lower_three, map_inv]
  · obtain rfl := Set.mem_singleton_iff.mp hg
    change χ (reflectGammaZero 3 (negativeId 3)) = (χ (negativeId 3))⁻¹
    rw [reflect_negative_three, map_inv]

end OggCES.J0.CubicCharacter
