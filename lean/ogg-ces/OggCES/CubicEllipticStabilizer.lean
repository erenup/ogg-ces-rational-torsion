import OggCES.CubicParabolicMultipliers
import OggCES.TernaryAnalyticCharacters
import OggCES.CommonEllipticStabilizer

/-! # The order-three stabilizer above a common zero of j(z) and j(Nz) -/

noncomputable section
namespace OggCES.J0.CubicDescent
open UpperHalfPlane ModularGroup Matrix CubicCharacter
open scoped MatrixGroups Modular

private theorem fixes_rho : (S*T) • ρ = ρ := stabilizer_ρ.mpr (by simp)

/-- The orbit used in the uniformization of the order-three elliptic points. -/
theorem analyticJ_rho_zero : analyticJ ρ = 0 := by
  rw [← gammaTwo_cube]
  suffices h : gammaTwo ρ = 0 by rw [h]; norm_num
  by_contra h
  have eqn := congrArg gammaTwo fixes_rho
  rw [mul_smul,gammaTwo_S,gammaTwo_transform] at eqn
  have one : ((thetaTwo T).val : ℂ) = 1 := by
    apply mul_right_cancel₀ h
    simpa only [one_mul] using eqn
  have ch : thetaTwo T = 1 := Subtype.ext (Units.ext one)
  have e := thetaTwo_T_exponent
  rw [ch,exponent_one] at e
  exact (by decide : (0:ZMod 3) ≠ -1) e

/-- If both modular coordinates vanish at a lift z, Γ₀(N) contains a matrix
fixing z with trace one. Its action on the r twist branches can thus be read
from its diagonal entries modulo r for every r dividing N. -/
theorem gamma0_stabilizer_at_common_zero {N : ℕ} (np : 0 < N) (z : ℍ)
    (first : analyticJ z = 0) (last : analyticJ (dilatePoint N np z) = 0) :
    ∃ g : CongruenceSubgroup.Gamma0 N, g.val • z = z ∧ g.val 0 0 + g.val 1 1 = 1 := by
  obtain ⟨g,fixed,tr,_⟩ := common_coordinate_stabilizer np ρ z (S*T) fixes_rho
    (analyticJ_rho_zero.trans first.symm) (analyticJ_rho_zero.trans last.symm)
  exact ⟨g,fixed,(Matrix.trace_fin_two _).symm.trans (tr.trans (by decide : (S*T : SL(2,ℤ)).val.trace = 1))⟩

end OggCES.J0.CubicDescent
