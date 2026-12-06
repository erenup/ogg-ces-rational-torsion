import OggCES.GammaZeroTwoCharacterInterpolation

/-! # The characters on the actual image of Γ₀(2) modulo 2^f -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

private abbrev projection (f : ℕ) := (reduceOn 2 (2^f)).rangeRestrict
private abbrev imageAt (f : ℕ) := (reduceOn 2 (2^f)).range

private theorem pull_period {A : Type*} [Group A] {f : ℕ} (χ : imageAt f →* A) :
    CongruenceAt (2^f) (χ.comp (projection f)) := by
  intro g hg
  change χ (projection f g) = 1
  rw [show projection f g = 1 from Subtype.ext (Gamma_mem'.mp hg), map_one]

private theorem interpolation_kernel {A : Type*} [CommGroup A] {f : ℕ} (hf : 4 ≤ f)
    (x y : A) (hx : x^8 = 1) (hy : y^4 = 1) :
    (projection f).ker ≤ (levelTwoInterpolation x y hx hy).ker := by
  intro g hg
  have id := congrArg Subtype.val (show projection f g = 1 from hg)
  have per : g.val ∈ Gamma (2^f) := Gamma_mem'.mpr id
  exact levelTwoInterpolation_congruence x y hx hy g
    (TraceCongruence.gamma_anti (show 16 ∣ 2^f from pow_dvd_pow 2 hf) per)

def finiteTwoInterpolation {A : Type*} [CommGroup A] {f : ℕ} (hf : 4 ≤ f)
    (x y : A) (hx : x^8 = 1) (hy : y^4 = 1) : imageAt f →* A :=
  (projection f).liftOfSurjective (reduceOn 2 (2^f)).rangeRestrict_surjective
    ⟨levelTwoInterpolation x y hx hy, interpolation_kernel hf x y hx hy⟩

theorem finiteTwoInterpolation_apply {A : Type*} [CommGroup A] {f : ℕ} (hf : 4 ≤ f)
    (x y : A) (hx : x^8 = 1) (hy : y^4 = 1) (g : Gamma0 2) :
    finiteTwoInterpolation hf x y hx hy ((reduceOn 2 (2^f)).rangeRestrict g) = levelTwoInterpolation x y hx hy g :=
  MonoidHom.liftOfRightInverse_comp_apply ..

private def evalTwo (f : ℕ) (χ : imageAt f →* ℂˣ) : rootsOfUnity 8 ℂ × rootsOfUnity 4 ℂ :=
  (⟨χ (projection f (translation 2)), levelTwo_translation_eighth (χ.comp (projection f)) (pull_period χ)⟩,
   ⟨χ (projection f ellipticTwo), levelTwo_elliptic_fourth (χ.comp (projection f))⟩)

/-- Evaluation at T and R₂ identifies the character group with μ₈ × μ₄
already at level 16, and at every larger power of two. -/
def gammaZeroTwoCharacterEquiv {f : ℕ} (hf : 4 ≤ f) :
    ((reduceOn 2 (2^f)).range →* ℂˣ) ≃* (rootsOfUnity 8 ℂ × rootsOfUnity 4 ℂ) where
  toFun := evalTwo f
  invFun := fun v ↦ finiteTwoInterpolation hf v.1.val v.2.val v.1.property v.2.property
  left_inv χ := by
    let v := evalTwo f χ
    let ψ := finiteTwoInterpolation hf v.1.val v.2.val v.1.property v.2.property
    obtain ⟨ht, hr⟩ := levelTwoInterpolation_values v.1.val v.2.val v.1.property v.2.property
    have same : ψ.comp (projection f) = χ.comp (projection f) := by
      apply levelTwo_character_ext
      · exact (finiteTwoInterpolation_apply hf _ _ _ _ _).trans ht
      · exact (finiteTwoInterpolation_apply hf _ _ _ _ _).trans hr
    apply DFunLike.ext
    intro g
    obtain ⟨a, rfl⟩ := (reduceOn 2 (2^f)).rangeRestrict_surjective g
    exact DFunLike.congr_fun same a
  right_inv v := by
    obtain ⟨ht, hr⟩ := levelTwoInterpolation_values v.1.val v.2.val v.1.property v.2.property
    exact Prod.ext (Subtype.ext ((finiteTwoInterpolation_apply hf _ _ _ _ _).trans ht))
      (Subtype.ext ((finiteTwoInterpolation_apply hf _ _ _ _ _).trans hr))
  map_mul' χ ψ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

end OggCES.J0.DyadicCharacter

