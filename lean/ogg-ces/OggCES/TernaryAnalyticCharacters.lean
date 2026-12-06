import OggCES.CubicKernelBasis
import OggCES.TernaryEtaTransformations

/-! # Cubic transformation laws on all integral matrices

The generator calculations give the transformation laws on SL₂(ℤ)
and Γ₀(3), including their principal congruence kernels. -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open Matrix CongruenceSubgroup ModularGroup UpperHalfPlane RationalTranslation
open scoped MatrixGroups

private theorem generated_transform {G : Type*} [Group G] (ρ : G →* SL(2,ℤ))
    (χ : G →* ℂˣ) (f : ℍ → ℂ) {generators : Set G} (generate : Subgroup.closure generators = ⊤)
    (step : ∀ g ∈ generators, ∀ z : ℍ, f (ρ g • z) = (χ g : ℂ) * f z)
    (g : G) : ∀ z : ℍ, f (ρ g • z) = (χ g : ℂ) * f z := by
  have mem : g ∈ Subgroup.closure generators := generate ▸ Subgroup.mem_top g
  induction mem using Subgroup.closure_induction with
  | mem g hg => exact step g hg
  | one => simp
  | mul g h _ _ ih jh =>
    intro z
    rw [map_mul, mul_smul, ih, jh, map_mul, Units.val_mul, mul_assoc]
  | inv g _ ih =>
    intro z
    have eqn := ih (ρ g⁻¹ • z)
    rw [map_inv, smul_inv_smul] at eqn
    rw [map_inv, map_inv, Units.val_inv_eq_inv_val]
    calc f ((ρ g)⁻¹ • z) = (χ g : ℂ)⁻¹ * ((χ g : ℂ) * f ((ρ g)⁻¹ • z)) := by
           rw [inv_mul_cancel_left₀ (Units.ne_zero _)]
         _ = _ := congrArg ((χ g : ℂ)⁻¹ * ·) eqn.symm

private theorem value_of_exponent {u : MuThree} {t : ZMod 3} (h : exponent u = t) :
    (u.val : ℂ) = (phaseUnit (Multiplicative.ofAdd t) : ℂ) := by
  rw [← h]
  change (u.val : ℂ) = ((exponentRoot (exponentRoot.symm u)).val : ℂ)
  rw [exponentRoot.apply_symm_apply]

theorem thetaTwo_T_value : ((thetaTwo T).val : ℂ) = (phase 3)⁻¹ :=
  (value_of_exponent thetaTwo_T_exponent).trans phaseUnit_inverse_generator

theorem thetaB_T_value : ((thetaB (translation 3)).val : ℂ) = (phase 3)⁻¹ :=
  (value_of_exponent thetaB_T_exponent).trans phaseUnit_inverse_generator

theorem thetaB_lower_value : ((thetaB (lowerGenerator 3)).val : ℂ) = (phase 3)⁻¹ :=
  (value_of_exponent thetaB_lower_exponent).trans phaseUnit_inverse_generator

theorem thetaTwo_lower : thetaTwo (lowerGenerator 3).val = 1 := by
  apply exponentRoot.symm.injective
  apply Multiplicative.toAdd.injective
  rw [map_one, toAdd_one]
  exact thetaTwo_lower_exponent

private theorem thetaTwo_S : thetaTwo S = 1 := by
  change exponentRoot (Multiplicative.ofAdd ((-1) * (modularCharacter S).toAdd)) = 1
  rw [modularCharacter_S, mul_zero]
  exact map_one exponentRoot

private theorem thetaB_negative : thetaB (negativeId 3) = 1 := by
  change exponentRoot (combination _ _ (-1) (-1) (negativeId 3)) = 1
  exact (map_one exponentRoot : exponentRoot 1 = 1)

/-- The multiplier of the analytic cube root E₄/η⁸ on every integral matrix. -/
theorem gammaTwo_transform (g : SL(2,ℤ)) (z : ℍ) :
    gammaTwo (g • z) = ((thetaTwo g).val : ℂ) * gammaTwo z := by
  apply generated_transform (MonoidHom.id _) ((rootsOfUnity 3 ℂ).subtype.comp thetaTwo)
    gammaTwo SpecialLinearGroup.SL2Z_generators _ g z
  rintro a (rfl | ha)
  · intro w
    change gammaTwo (S • w) = ((thetaTwo S).val : ℂ) * gammaTwo w
    rw [gammaTwo_S, thetaTwo_S]
    simp
  · obtain rfl := Set.mem_singleton_iff.mp ha
    intro w
    change gammaTwo (T • w) = ((thetaTwo T).val : ℂ) * gammaTwo w
    rw [gammaTwo_T, thetaTwo_T_value]

/-- The multiplier of the actual eta quotient on every matrix of Γ₀(3). -/
theorem etaQuotient_transform (g : Gamma0 3) (z : ℍ) :
    etaQuotient (g.val • z) = ((thetaB g).val : ℂ) * etaQuotient z := by
  apply generated_transform (Gamma0 3).subtype ((rootsOfUnity 3 ℂ).subtype.comp thetaB)
    etaQuotient gammaZeroThree_generators _ g z
  rintro a (rfl | rfl | ha)
  · intro w
    change etaQuotient (T • w) = ((thetaB (translation 3)).val : ℂ) * etaQuotient w
    rw [etaQuotient_T, thetaB_T_value]
  · intro w
    change etaQuotient ((lowerGenerator 3).val • w) =
      ((thetaB (lowerGenerator 3)).val : ℂ) * etaQuotient w
    rw [etaQuotient_lower, thetaB_lower_value]
  · obtain rfl := Set.mem_singleton_iff.mp ha
    intro w
    change etaQuotient ((-1 : SL(2,ℤ)) • w) = ((thetaB (negativeId 3)).val : ℂ) * etaQuotient w
    rw [thetaB_negative, SL_neg_smul, one_smul]
    simp

theorem gammaTwo_principal_invariant {g : SL(2,ℤ)} (hg : g ∈ Gamma 3) (z : ℍ) :
    gammaTwo (g • z) = gammaTwo z := by
  rw [gammaTwo_transform, modular_complex_trivial_on_principal thetaTwo hg]
  simp

theorem etaQuotient_principal_invariant (g : Gamma0 3) (hg : g.val ∈ Gamma 9) (z : ℍ) :
    etaQuotient (g.val • z) = etaQuotient z := by
  rw [etaQuotient_transform, gammaZeroThree_complex_trivial_on_principal thetaB g hg]
  simp

theorem etaQuotient_cube_invariant (g : Gamma0 3) (z : ℍ) :
    etaQuotient (g.val • z)^3 = etaQuotient z^3 := by
  have pow : (thetaB g).val^3 = 1 := (thetaB g).property
  have hp : ((thetaB g).val : ℂ)^3 = 1 := congrArg (fun u : ℂˣ ↦ (u : ℂ)) pow
  rw [etaQuotient_transform, mul_pow, hp, one_mul]

end OggCES.J0.CubicCharacter
