import OggCES.GammaZeroTwoCharacterBounds
import OggCES.DyadicCharacterUniversality
import OggCES.DyadicQuaternionPresentation

/-! # Interpolation of congruence characters on the two generators -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter DyadicCohomology
open scoped MatrixGroups

variable {A : Type*} [CommGroup A]

def octicEvaluation (x : A) (hx : x^8 = 1) : Gamma0 2 →* A :=
  (residuePower x hx).toMultiplicativeLeft.comp octicCharacter

theorem octicEvaluation_translation (x : A) (hx : x^8 = 1) : octicEvaluation x hx (translation 2) = x := by
  change (residuePower x hx (octicExponent (translation 2))).toMul = x
  rw [octic_translation]
  simpa only [Int.cast_one, zpow_one] using residuePower_intCast x hx (1:ℤ)

theorem octicEvaluation_elliptic (x : A) (hx : x^8 = 1) : octicEvaluation x hx ellipticTwo = 1 := by
  change (residuePower x hx (octicExponent ellipticTwo)).toMul = 1
  rw [octic_elliptic, map_zero]
  rfl

theorem octicEvaluation_principal (x : A) (hx : x^8 = 1) : CongruenceAt 16 (octicEvaluation x hx) := by
  intro g hg
  change (residuePower x hx (octicExponent g)).toMul = 1
  rw [octic_principal hg, map_zero]
  rfl

theorem quartic_ellipticTwo : quarticExponent ellipticTwo.val = 1 := by decide

def quarticEvaluationTwo (y : A) (hy : y^4 = 1) : Gamma0 2 →* A :=
  (evaluateFourthRoot y hy).comp (psiTwo.comp (Gamma0 2).subtype)

theorem quarticEvaluationTwo_translation (y : A) (hy : y^4 = 1) : quarticEvaluationTwo y hy (translation 2) = y := by
  change y^(quarticExponent T).val = y
  rw [quartic_T]
  exact pow_one y

theorem quarticEvaluationTwo_elliptic (y : A) (hy : y^4 = 1) : quarticEvaluationTwo y hy ellipticTwo = y := by
  change y^(quarticExponent ellipticTwo.val).val = y
  rw [quartic_ellipticTwo]
  exact pow_one y

theorem quarticEvaluationTwo_principal (y : A) (hy : y^4 = 1) : CongruenceAt 4 (quarticEvaluationTwo y hy) := by
  intro g hg
  change y^(quarticExponent g.val).val = 1
  rw [quartic_principal hg]
  simp

private theorem quotient_eighth {x y : A} (hx : x^8 = 1) (hy : y^4 = 1) : (x/y)^8 = 1 := by
  rw [div_pow, hx, show (8:ℕ) = 4*2 by decide, pow_mul, hy, one_pow, div_one]

def levelTwoInterpolation (x y : A) (hx : x^8 = 1) (hy : y^4 = 1) : Gamma0 2 →* A :=
  octicEvaluation (x/y) (quotient_eighth hx hy) * quarticEvaluationTwo y hy

theorem levelTwoInterpolation_values (x y : A) (hx : x^8 = 1) (hy : y^4 = 1) :
    levelTwoInterpolation x y hx hy (translation 2) = x ∧ levelTwoInterpolation x y hx hy ellipticTwo = y := by
  simp [levelTwoInterpolation, octicEvaluation_translation, octicEvaluation_elliptic,
    quarticEvaluationTwo_translation, quarticEvaluationTwo_elliptic]

theorem levelTwoInterpolation_congruence (x y : A) (hx : x^8 = 1) (hy : y^4 = 1) :
    CongruenceAt 16 (levelTwoInterpolation x y hx hy) := by
  intro g hg
  rw [levelTwoInterpolation, MonoidHom.mul_apply, octicEvaluation_principal _ _ g hg,
    quarticEvaluationTwo_principal _ _ g (TraceCongruence.gamma_anti (by decide : 4 ∣ 16) hg), one_mul]

theorem levelTwoInterpolation_unique (x y : A) (hx : x^8 = 1) (hy : y^4 = 1) :
    ∃! χ : Gamma0 2 →* A, CongruenceAt 16 χ ∧ χ (translation 2) = x ∧ χ ellipticTwo = y := by
  obtain ⟨ht, hr⟩ := levelTwoInterpolation_values x y hx hy
  exact ⟨_, ⟨levelTwoInterpolation_congruence x y hx hy, ht, hr⟩,
    fun χ h ↦ levelTwo_character_ext (h.2.1.trans ht.symm) (h.2.2.trans hr.symm)⟩

end OggCES.J0.DyadicCharacter

