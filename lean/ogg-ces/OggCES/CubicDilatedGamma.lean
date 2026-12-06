import OggCES.CubicRationalCyclicDescent
import OggCES.CubicRationalFactors

/-! # A rational cube root of j(3z) on X₀(3M) for 3 ∣ M -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CongruenceSubgroup CubicCharacter IntegralFourier

theorem gamma_fixed {M : ℕ} (three : 3 ∣ M) :
    gammaGenerator.value ∈ slashFixed (descentSubgroup M 3) := by
  intro g hg
  have e : modularCharacter g = 1 := (kernel_iff three ⟨g,hg.1⟩).mpr hg
  have t : thetaTwo g = 1 := by
    change exponentRoot (Multiplicative.ofAdd ((-1 : ZMod 3) * (modularCharacter g).toAdd)) = 1
    rw [e, toAdd_one, mul_zero]
    exact map_one exponentRoot
  rw [gammaGenerator_slash,t,map_one,one_mul]

/-- The rationality and the cube identity hold in the normalized curve's
own function field. -/
theorem dilated_gamma_root {M : ℕ} (mp : 0 < M) (three : 3 ∣ M) :
    ∃ a : jField (3*M), fieldEmbedding (3*M) a = towerMultiply (by decide : 0<3) gammaGenerator.value ∧
      a^3 = degeneracy (by decide : 3≠0) (dvd_refl (3*M)) (rationalJ M) := by
  let rp : 0<3 := by decide
  have rational (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
      towerGalois σ gammaGenerator.value = gammaGenerator.value :=
    Subtype.ext (gammaTwo_expansion.fixed_coefficients gammaTwo_modular (complexLift σ).toRingEquiv)
  obtain ⟨a,ha⟩ := (gammaZero_rational_fixed (Nat.mul_pos rp mp) (towerMultiply rp gammaGenerator.value)).mp
    ⟨multiply_fixed rp (gamma_fixed three),fun σ ↦ congrArg Subtype.val
      ((galois_multiply rp σ _).trans (congrArg (towerMultiply rp) (rational σ)))⟩
  refine ⟨a,ha,?_⟩
  apply (fieldEmbedding (3*M)).injective
  rw [map_pow,show fieldEmbedding (3*M) a = _ from ha,← map_pow,gammaCube_rational M]
  exact multiply_degeneracy rp (dvd_refl (3*M)) (rationalJ M)

end OggCES.J0.CubicDescent
