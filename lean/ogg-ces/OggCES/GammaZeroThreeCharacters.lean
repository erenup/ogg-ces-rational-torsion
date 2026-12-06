import OggCES.GammaZeroThreeGenerators
import OggCES.TernaryParabolicCoordinates

/-! # All cubic characters of Γ₀(3)

Evaluation at the upper and lower unipotents is a bijection with
`ZMod 3 × ZMod 3`. It follows that every character kills Γ(9). -/

namespace OggCES.J0.CubicCharacter

open Matrix CongruenceSubgroup
open scoped MatrixGroups

/-- Linear combination of the upper and divided lower coordinates. -/
def combination {M : ℕ} (pos : 0 < M) (hM : 3 ∣ M) (x y : ZMod 3) :
    Gamma0 M →* Exponents :=
  scale x (upperCharacter M) * scale y (lowerCharacter pos hM)

theorem combination_apply {M : ℕ} (pos : 0 < M) (hM : 3 ∣ M)
    (x y : ZMod 3) (g : Gamma0 M) :
    (combination pos hM x y g).toAdd =
      x * ((g.val 0 1 : ZMod 3) * g.val 1 1) +
      y * ((((g.val 1 0 / (M : ℤ)) : ℤ) : ZMod 3) * g.val 0 0) := by
  change x * (upperCharacter M g).toAdd + y * (lowerCharacter pos hM g).toAdd = _
  rw [upperCharacter_apply hM, lowerCharacter_apply]

@[simp] theorem combination_translation {M : ℕ} (pos : 0 < M) (hM : 3 ∣ M) (x y : ZMod 3) :
    (combination pos hM x y (translation M)).toAdd = x := by
  rw [combination_apply]
  change x * (1 * 1) + y * ((((0 : ℤ) / (M : ℤ) : ℤ) : ZMod 3) * 1) = x
  simp

@[simp] theorem combination_lower {M : ℕ} (pos : 0 < M) (hM : 3 ∣ M) (x y : ZMod 3) :
    (combination pos hM x y (lowerGenerator M)).toAdd = y := by
  rw [combination_apply]
  change x * (0 * 1) + y * ((((M : ℤ) * 1 / (M : ℤ) : ℤ) : ZMod 3) * 1) = y
  have quotient : (M : ℤ) * 1 / (M : ℤ) = 1 := by
    rw [mul_one, Int.ediv_self (by exact_mod_cast pos.ne')]
  rw [quotient]
  simp

private theorem negativeId_value {M : ℕ} (χ : Gamma0 M →* Exponents) :
    (χ (negativeId M)).toAdd = 0 := by
  have rel : negativeId M * negativeId M = 1 := by
    apply Subtype.ext
    change (-1 : SL(2, ℤ)) * (-1) = 1
    simp
  have h := congrArg (fun g ↦ (χ g).toAdd) rel
  simp only [map_mul, toAdd_mul, map_one, toAdd_one] at h
  exact (by decide : ∀ x : ZMod 3, x+x=0 → x=0) _ h

theorem gammaZeroThree_eq_combination (χ : Gamma0 3 →* Exponents) :
    χ = combination (M := 3) (by decide) dvd_rfl
      (χ (translation 3)).toAdd (χ (lowerGenerator 3)).toAdd := by
  apply MonoidHom.eq_of_eqOn_dense gammaZeroThree_generators
  rintro g (rfl | rfl | hg)
  · apply Multiplicative.toAdd.injective
    rw [combination_translation]
  · apply Multiplicative.toAdd.injective
    rw [combination_lower]
  · obtain rfl := Set.mem_singleton_iff.mp hg
    apply Multiplicative.toAdd.injective
    rw [negativeId_value, negativeId_value]

/-- The parametrization of all nine cubic characters at level three. -/
def gammaZeroThreeEquiv : (Gamma0 3 →* Exponents) ≃ ZMod 3 × ZMod 3 where
  toFun χ := ((χ (translation 3)).toAdd, (χ (lowerGenerator 3)).toAdd)
  invFun xy := combination (M := 3) (by decide) dvd_rfl xy.1 xy.2
  left_inv χ := (gammaZeroThree_eq_combination χ).symm
  right_inv xy := by simp only [combination_translation, combination_lower]

theorem gammaZeroThree_trivial_on_principal (χ : Gamma0 3 →* Exponents)
    (g : Gamma0 3) (hg : g.val ∈ Gamma 9) : χ g = 1 := by
  obtain ⟨a, b⟩ := principal_coordinates (M := 3) (by decide) dvd_rfl g hg
  conv_lhs => rw [gammaZeroThree_eq_combination χ]
  apply Multiplicative.toAdd.injective
  change (χ (translation 3)).toAdd * (upperCharacter 3 g).toAdd +
    (χ (lowerGenerator 3)).toAdd * (lowerCharacter (by decide) dvd_rfl g).toAdd = 0
  rw [a, b, toAdd_one, mul_zero, mul_zero, add_zero]

end OggCES.J0.CubicCharacter
