import OggCES.LevelTwoEtaMultiplier
import OggCES.GammaZeroTwoCharacterInterpolation
import OggCES.DyadicQuarticDirichlet

/-! # The eta-character basis at dyadic level two -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

theorem levelTwo_eta_octic :
    levelTwoEtaCharacter = octicEvaluation (levelTwoEtaCharacter (translation 2))
      (levelTwo_eta_eighth _) :=
  levelTwo_character_ext (octicEvaluation_translation ..).symm
    (levelTwo_eta_elliptic.trans (octicEvaluation_elliptic ..).symm)

theorem levelTwo_eta_level16 : CongruenceAt 16 levelTwoEtaCharacter := by
  rw [levelTwo_eta_octic]
  exact octicEvaluation_principal (levelTwoEtaCharacter (translation 2)) (levelTwo_eta_eighth _)

/-- The fourth power of the lower unipotent detects the conductor of the eta multiplier. -/
theorem levelTwo_eta_nontrivial_level8 : ¬ CongruenceAt 8 levelTwoEtaCharacter := by
  intro h
  have principal : ((lowerGenerator 2)^4).val ∈ Gamma 8 := by apply Gamma_mem.mpr; decide
  have v := h _ principal
  have lower : lowerGenerator 2 = ellipticTwo * translation 2 := by simp [ellipticTwo]
  rw [map_pow, lower, map_mul, levelTwo_eta_elliptic, one_mul] at v
  exact (by decide : ¬ 8 ∣ 4)
    ((IsPrimitiveRoot.coe_units_iff.mp levelTwo_eta_translation_primitive).dvd_of_pow_eq_one 4 v)

/-- The character of η⁶ restricted to Γ₀(2). -/
def levelTwoQuartic : Gamma0 2 →* ℂˣ := etaSixCharacter.comp (Gamma0 2).subtype

theorem levelTwo_quartic_translation : (levelTwoQuartic (translation 2) : ℂ) = Complex.I := by
  change Complex.I ^ (quarticExponent T).val = Complex.I
  rw [quartic_T]
  exact pow_one _

theorem levelTwo_quartic_elliptic : (levelTwoQuartic ellipticTwo : ℂ) = Complex.I := by
  change Complex.I ^ (quarticExponent ellipticTwo.val).val = Complex.I
  rw [quartic_ellipticTwo]
  exact pow_one _

def levelTwoBasisCharacter (p : Fin 8 × Fin 4) : Gamma0 2 →* ℂˣ :=
  levelTwoEtaCharacter ^ p.1.val * levelTwoQuartic ^ p.2.val

private theorem primitive_unit_powers {n : ℕ} [NeZero n] {x y : ℂˣ}
    (prim : IsPrimitiveRoot x n) (hy : y^n = 1) : ∃ i < n, x^i = y := by
  have root : (y : ℂ)^n = 1 := congrArg Units.val hy
  obtain ⟨i, hi, e⟩ := (IsPrimitiveRoot.coe_units_iff.mpr prim).eq_pow_of_pow_eq_one root
  exact ⟨i, hi, Units.ext e⟩

/-- Unique expression in the multipliers of (η(z)/η(2z))³ and η⁶. -/
theorem levelTwo_eta_basis {f : ℕ} (χ : Gamma0 2 →* ℂˣ) (per : CongruenceAt (2^f) χ) :
    ∃! p : Fin 8 × Fin 4, χ = levelTwoBasisCharacter p := by
  have primR : IsPrimitiveRoot (levelTwoQuartic ellipticTwo) 4 := by
    apply IsPrimitiveRoot.coe_units_iff.mp
    rw [levelTwo_quartic_elliptic]
    exact Complex.isPrimitiveRoot_I
  have primT := IsPrimitiveRoot.coe_units_iff.mp levelTwo_eta_translation_primitive
  obtain ⟨k, hk, hR⟩ := primitive_unit_powers primR (levelTwo_elliptic_fourth χ)
  have ht : (χ (translation 2) / (levelTwoQuartic (translation 2))^k)^8 = 1 := by
    rw [div_pow, levelTwo_translation_eighth χ per, ← pow_mul,
      show k*8 = 4*(2*k) by omega, pow_mul, show (levelTwoQuartic (translation 2))^4 = 1 from etaSixCharacter_four _, one_pow, div_one]
  obtain ⟨a, ha, hA⟩ := primitive_unit_powers primT ht
  have atT := (eq_div_iff_mul_eq'.mp hA).symm
  refine ⟨(⟨a, ha⟩, ⟨k, hk⟩), levelTwo_character_ext ?_ ?_, ?_⟩
  · exact atT
  · change χ ellipticTwo = (levelTwoEtaCharacter ellipticTwo)^a * (levelTwoQuartic ellipticTwo)^k
    rw [levelTwo_eta_elliptic, one_pow, one_mul, hR]
  · rintro ⟨i, j⟩ hv
    have eqR := DFunLike.congr_fun hv ellipticTwo
    change χ ellipticTwo = (levelTwoEtaCharacter ellipticTwo)^i.val * (levelTwoQuartic ellipticTwo)^j.val at eqR
    rw [levelTwo_eta_elliptic, one_pow, one_mul] at eqR
    have ej := primR.pow_inj j.isLt hk (eqR.symm.trans hR.symm)
    have eqT := DFunLike.congr_fun hv (translation 2)
    change χ (translation 2) = (levelTwoEtaCharacter (translation 2))^i.val * (levelTwoQuartic (translation 2))^j.val at eqT
    rw [ej] at eqT
    have ei := primT.pow_inj i.isLt ha (mul_right_cancel (eqT.symm.trans atT))
    exact Prod.ext (Fin.ext ei) (Fin.ext ej)

end OggCES.J0.DyadicCharacter

