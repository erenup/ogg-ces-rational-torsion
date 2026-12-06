import OggCES.JacobiResidueCharacter
import OggCES.QuarticJacobiPhase
import OggCES.EtaCubePhaseEvaluation
import OggCES.DedekindEtaRatio
import OggCES.DyadicEtaTransformation
import OggCES.GammaZeroParabolicCharacters

/-! # The character of the cubed eta quotient at every positive odd level -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup ModularGroup UpperHalfPlane CubicCharacter Matrix
open scoped MatrixGroups

/-- The character ψ₂^((1−N)/2) times the Jacobi symbol of the lower right entry. -/
def etaCubeJacobiCharacter (N : ℕ) [NeZero N] : Gamma0 N →* ℂˣ :=
  (etaSixCharacter.comp (Gamma0 N).subtype) ^ ((1 - (N : ℤ)) / 2) *
    (jacobiUnits N ℂ).comp (diagonalUnit N)

theorem etaCubeJacobiCharacter_value (N : ℕ) [NeZero N] (g : Gamma0 N) :
    (etaCubeJacobiCharacter N g : ℂ) =
      (Complex.I ^ (quarticExponent g.val).val) ^ ((1 - (N : ℤ)) / 2) * (jacobiSym (g.val 1 1) N : ℂ) := by
  simp only [etaCubeJacobiCharacter, MonoidHom.mul_apply, MonoidHom.zpow_apply, MonoidHom.comp_apply,
    Units.val_mul, Units.val_zpow_eq_zpow_val, jacobiUnits_intCast (g.val 1 1) (diagonalUnit N g) rfl]
  rfl

private theorem eta_cube_at_positive_lower {p : ℕ} [NeZero p] (odd : Odd p) (g : Gamma0 p)
    (pos : 0 < (g.val 1 0 : ℤ)) (lo : Odd (g.val 1 0)) (w : ℍ) :
    etaRatio p (g.val • w) ^ 3 = (etaCubeJacobiCharacter p g : ℂ) * etaRatio p w ^ 3 := by
  obtain ⟨c, cp, cc, ratio⟩ := eta_ratio_positive_phase (NeZero.pos p) g.property pos w
  have oc : Odd c := by rw [cc, Int.odd_mul] at lo; exact_mod_cast lo.2
  have det := (det_fin_two g.val.val).symm.trans g.val.property
  rw [cc] at det
  obtain ⟨z, hz, phase⟩ := dilation_phase_quartic_jacobi (NeZero.pos p) cp odd oc
    (g.val 0 0) (g.val 0 1) (g.val 1 1) (by simpa using det)
  let o : ℤ := (1 - (p : ℤ)) / 2
  have even : 1 - (p : ℤ) = 2 * o := by obtain ⟨a, ha⟩ := odd; dsimp [o]; omega
  have even8 : 1 - (p : ZMod 8) = 2 * (o : ZMod 8) := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one] using
      congrArg (fun v : ℤ ↦ (v : ZMod 8)) even
  have eqn : quarticFormula (g.val 0 0) (g.val 0 1) ((p * c : ℕ) : ZMod 4) (g.val 1 1) = quarticExponent g.val := by
    simp only [quarticExponent, cc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  rw [eqn, even8] at phase
  have co : IsCoprime (g.val 1 1) (p : ℤ) := ⟨g.val 0 0, -(g.val 0 1) * (c : ℤ), by linarith only [det]⟩
  have ev := eta_cube_phase_evaluation z o (jacobiSym (g.val 1 1) p) (quarticExponent g.val).val
    (jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp co)) phase
  rw [ratio, mul_pow, ← Complex.exp_nat_mul, etaCubeJacobiCharacter_value]
  change _ = (Complex.I ^ (quarticExponent g.val).val) ^ o * _ * _
  rw [← ev, hz]
  congr 2
  push_cast
  ring

/-- At every positive odd level, (η(z)/η(pz))³ transforms by the actual quartic
eta character and the Jacobi symbol on all of Γ₀(p). -/
theorem eta_cube_jacobi_transformation {p : ℕ} [NeZero p] (odd : Odd p) (g : Gamma0 p) (z : ℍ) :
    etaRatio p (g.val • z) ^ 3 = (etaCubeJacobiCharacter p g : ℂ) * etaRatio p z ^ 3 := by
  let χ := etaCubeJacobiCharacter p
  let P := fun g : Gamma0 p ↦ ∀ w : ℍ, etaRatio p (g.val • w) ^ 3 = (χ g : ℂ) * etaRatio p w ^ 3
  have cancel (u v : Gamma0 p) (hu : P u) (huv : P (u * v)) : P v := by
    intro w
    apply mul_left_cancel₀ (χ u).ne_zero
    rw [← hu]
    simpa only [Subgroup.coe_mul, mul_smul, map_mul, Units.val_mul, mul_assoc] using huv w
  apply odd_lower_entry_test odd P cancel _ g z
  intro u lo
  by_cases pos : 0 < (u.val 1 0 : ℤ)
  · exact eta_cube_at_positive_lower odd u pos lo
  · have ent : ((u⁻¹).val 1 0 : ℤ) = -(u.val 1 0) := by
      change ((u.val)⁻¹ 1 0 : ℤ) = _
      rw [SpecialLinearGroup.SL2_inv_expl]
      rfl
    have neg : (u.val 1 0 : ℤ) < 0 := by obtain ⟨a, ha⟩ := lo; omega
    have pinv : P u⁻¹ := eta_cube_at_positive_lower odd _ (by rw [ent]; omega) (ent ▸ lo.neg)
    exact cancel u⁻¹ u pinv (by simp [P])

end OggCES.J0.DyadicCharacter


