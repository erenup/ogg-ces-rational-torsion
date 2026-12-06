import OggCES.ComplexCubicCharacters

/-! # The characters used to cancel cubic multipliers

The two coordinates are normalized to the actual multipliers of E₄/η⁸
and (η(z)/η(3z))⁴. Their exponents are (−1,0) and (−1,−1). -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

abbrev MuThree := rootsOfUnity 3 ℂ

/-- Complex character with exponent −1 on T. -/
def thetaTwo : SL(2, ℤ) →* MuThree :=
  exponentRoot.toMonoidHom.comp (scale (-1) modularCharacter)

/-- Complex character with exponent −1 on both parabolic generators. -/
def thetaB : Gamma0 3 →* MuThree :=
  exponentRoot.toMonoidHom.comp (combination (M:=3) (by decide) dvd_rfl (-1) (-1))

def exponent (u : MuThree) : ZMod 3 := (exponentRoot.symm u).toAdd

private theorem exponent_map (u : Exponents) : exponent (exponentRoot u) = u.toAdd := by
  simp [exponent]

private theorem exponent_pow (u : MuThree) (t : ZMod 3) :
    exponent (u^t.val) = t * exponent u := by
  simp only [exponent, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

private theorem exponent_mul (u v : MuThree) : exponent (u*v) = exponent u + exponent v := by
  simp [exponent]

@[simp] theorem thetaTwo_T_exponent : exponent (thetaTwo T) = -1 := by
  change exponent (exponentRoot _) = _
  rw [exponent_map]
  rfl

@[simp] theorem thetaTwo_lower_exponent : exponent (thetaTwo (lowerGenerator 3).val) = 0 := by
  change exponent (exponentRoot _) = _
  rw [exponent_map]
  rfl

@[simp] theorem thetaB_T_exponent : exponent (thetaB (translation 3)) = -1 := by
  change exponent (exponentRoot _) = _
  rw [exponent_map, combination_translation]

@[simp] theorem thetaB_lower_exponent : exponent (thetaB (lowerGenerator 3)) = -1 := by
  change exponent (exponentRoot _) = _
  rw [exponent_map, combination_lower]

/-- Powers of the actual j-root character give every complex cubic character
of SL₂(ℤ), with a unique exponent. -/
def thetaTwoPowersEquiv : (SL(2, ℤ) →* MuThree) ≃ ZMod 3 where
  toFun χ := -exponent (χ T)
  invFun k := thetaTwo ^ k.val
  left_inv χ := by
    apply exponentRoot.symm.monoidHomCongrRight.injective
    apply modularEquiv.injective
    change exponent (thetaTwo T ^ (-exponent (χ T)).val) = exponent (χ T)
    rw [exponent_pow, thetaTwo_T_exponent]
    ring
  right_inv k := by
    change -exponent (thetaTwo T ^ k.val) = k
    rw [exponent_pow, thetaTwo_T_exponent]
    ring

theorem existsUnique_thetaTwo_power (χ : SL(2, ℤ) →* MuThree) :
    ∃! k : ZMod 3, thetaTwo ^ k.val = χ :=
  ⟨thetaTwoPowersEquiv χ, thetaTwoPowersEquiv.symm_apply_apply χ, fun _ eqn ↦
    thetaTwoPowersEquiv.symm.injective (eqn.trans (thetaTwoPowersEquiv.symm_apply_apply χ).symm)⟩

/-- A product of powers of the two characters, with the eta-quotient
exponent first and the j-root exponent second. -/
def basisCharacter (i k : ZMod 3) : Gamma0 3 →* MuThree :=
  (thetaTwo.comp (Gamma0 3).subtype)^k.val * thetaB^i.val

private theorem basis_at_translation (i k : ZMod 3) :
    exponent (basisCharacter i k (translation 3)) = -k-i := by
  change exponent (thetaTwo T ^ k.val * thetaB (translation 3) ^ i.val) = _
  rw [exponent_mul, exponent_pow, exponent_pow, thetaTwo_T_exponent, thetaB_T_exponent]
  ring

private theorem basis_at_lower (i k : ZMod 3) :
    exponent (basisCharacter i k (lowerGenerator 3)) = -i := by
  change exponent (thetaTwo (lowerGenerator 3).val ^ k.val * thetaB (lowerGenerator 3) ^ i.val) = _
  rw [exponent_mul, exponent_pow, exponent_pow, thetaTwo_lower_exponent, thetaB_lower_exponent]
  ring

/-- The inverse of this bijection is exactly (i,k) ↦ θ₂ᵏ θ_bⁱ.
It gives existence and uniqueness of the exponents in the kernel lemma. -/
def analyticBasisEquiv : (Gamma0 3 →* MuThree) ≃ ZMod 3 × ZMod 3 where
  toFun χ := (-exponent (χ (lowerGenerator 3)),
    exponent (χ (lowerGenerator 3)) - exponent (χ (translation 3)))
  invFun ik := basisCharacter ik.1 ik.2
  left_inv χ := by
    apply exponentRoot.symm.monoidHomCongrRight.injective
    apply gammaZeroThreeEquiv.injective
    apply Prod.ext
    · change exponent (basisCharacter _ _ (translation 3)) = exponent (χ (translation 3))
      rw [basis_at_translation]
      ring
    · change exponent (basisCharacter _ _ (lowerGenerator 3)) = exponent (χ (lowerGenerator 3))
      rw [basis_at_lower, neg_neg]
  right_inv ik := by
    apply Prod.ext
    · change -exponent (basisCharacter ik.1 ik.2 (lowerGenerator 3)) = ik.1
      rw [basis_at_lower, neg_neg]
    · change exponent (basisCharacter ik.1 ik.2 (lowerGenerator 3)) -
        exponent (basisCharacter ik.1 ik.2 (translation 3)) = ik.2
      rw [basis_at_lower, basis_at_translation]
      ring

theorem existsUnique_analytic_characters (χ : Gamma0 3 →* MuThree) :
    ∃! ik : ZMod 3 × ZMod 3, basisCharacter ik.1 ik.2 = χ :=
  ⟨analyticBasisEquiv χ, analyticBasisEquiv.symm_apply_apply χ, fun _ eqn ↦
    analyticBasisEquiv.symm.injective (eqn.trans (analyticBasisEquiv.symm_apply_apply χ).symm)⟩

end OggCES.J0.CubicCharacter
