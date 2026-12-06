import OggCES.AllLevelEtaTwistCharacter
import OggCES.GammaZeroTwoGenerators

/-! # The analytic multiplier of ε₂ = (η(z)/η(2z))³ -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Filter UpperHalfPlane Matrix CongruenceSubgroup CongruenceFourier ModularGroup ModularForm
  CubicCharacter TernaryUnits PadicDisc
open scoped MatrixGroups

private theorem levelTwoWeight : ∑ d ∈ (2:ℕ).divisors, pair 1 2 d = 0 :=
  pair_sum (by decide) (by decide)

theorem levelTwo_eta_shape (z : ℍ) : etaTwist 2 (pair 1 2) z = cubeEta 2 z := by
  calc
    _ = etaProduct 2 (fun d ↦ ((3:ℕ):ℤ)*pair 1 2 d) z := rfl
    _ = (eta (((1:ℕ):ℂ)*z) / eta (((2:ℕ):ℂ)*z))^((3:ℕ):ℤ) := pair_product (N := 2) (d := 1) (e := 2) (by decide) (by decide) _ z
    _ = _ := by rw [Nat.cast_one, one_mul, zpow_natCast]; rfl

def levelTwoEtaCharacter : Gamma0 2 →* ℂˣ :=
  (rootsOfUnity 8 ℂ).subtype.comp (etaTwistMultiplier (pair 1 2) levelTwoWeight)

theorem levelTwo_eta_transform (g : Gamma0 2) (z : ℍ) :
    cubeEta 2 (g.val • z) = (levelTwoEtaCharacter g : ℂ) * cubeEta 2 z := by
  rw [← levelTwo_eta_shape, ← levelTwo_eta_shape]
  exact etaTwist_transform_all _ levelTwoWeight g z

theorem levelTwo_eta_translation : (levelTwoEtaCharacter (translation 2) : ℂ) = (RationalTranslation.phase 8)⁻¹ := by
  have t : twistOrder 2 (pair 1 2) = -1 := by decide
  change ((etaTwistMultiplier (pair 1 2) levelTwoWeight (translation 2) : ℂˣ) : ℂ) = _
  rw [etaTwistMultiplier_translation, t, _root_.zpow_neg_one]

theorem levelTwo_eta_translation_primitive : IsPrimitiveRoot (levelTwoEtaCharacter (translation 2) : ℂ) 8 := by
  rw [levelTwo_eta_translation]
  exact (RationalTranslation.phase_primitive (by decide : 0 < 8)).inv

/-- The fixed point (1+i)/2 of R₂ lies in the upper half-plane. -/
theorem ellipticTwo_fixed : ∃ z : ℍ, ellipticTwo.val • z = z := by
  let z : ℍ := ⟨(1+Complex.I)/2, by norm_num⟩
  refine ⟨z, UpperHalfPlane.ext ?_⟩
  rw [coe_specialLinearGroup_apply]
  change ((↑(ellipticTwo.val 0 0) : ℂ)*z + ↑(ellipticTwo.val 0 1)) /
      ((↑(ellipticTwo.val 1 0) : ℂ)*z + ↑(ellipticTwo.val 1 1)) = (z : ℂ)
  rw [show ellipticTwo.val 0 0 = 1 by decide, show ellipticTwo.val 0 1 = -1 by decide,
    show ellipticTwo.val 1 0 = 2 by decide, show ellipticTwo.val 1 1 = -1 by decide]
  norm_num [z, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem levelTwo_eta_elliptic : levelTwoEtaCharacter ellipticTwo = 1 := by
  obtain ⟨z, hz⟩ := ellipticTwo_fixed
  exact congrArg Subtype.val (etaTwistMultiplier_at_fixed_point _ levelTwoWeight ellipticTwo hz)

theorem levelTwo_eta_negative : levelTwoEtaCharacter (negativeId 2) = 1 := by
  rw [← ellipticTwo_sq, map_pow, levelTwo_eta_elliptic, one_pow]

theorem levelTwo_eta_eighth (g : Gamma0 2) : (levelTwoEtaCharacter g)^8 = 1 :=
  (etaTwistMultiplier _ levelTwoWeight g).property

end OggCES.J0.DyadicCharacter

