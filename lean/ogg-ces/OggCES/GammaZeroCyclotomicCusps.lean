import OggCES.GammaOneFourierCuspCover
import OggCES.GammaOneFourierCuspGalois
import OggCES.GammaOneForgetfulDegree
import Theorems.Thm_AlgebraicCurve_Place_restrictAlong_surjective

/-! # The finite cyclotomic action on the actual cusps of X₁(N) and X₀(N) -/

noncomputable section
namespace OggCES.J1.Cuspidal
open AlgebraicCurve ModularCurve OggCES.J0 CongruenceFourier
open scoped MatrixGroups

variable (N : ℕ) [NeZero N]

private def conjugateHom : GaloisGroup →* (algebraicConstants ≃ₐ[ℚ] algebraicConstants) where
  toFun := fourierConjugate
  map_one' := by ext x; simp [fourierConjugate]
  map_mul' σ τ := by ext x; simp [fourierConjugate]

/-- The cyclotomic residue of an arithmetic automorphism, in the Fourier embedding. -/
def cuspDeterminant : GaloisGroup →* (ZMod N)ˣ :=
  (levelDeterminant ⟨N, NeZero.pos N⟩).comp conjugateHom

theorem cuspDeterminant_surjective : Function.Surjective (cuspDeterminant N) :=
  exists_fourier_determinant N

/-- The action on geometric cusps of X₁(N) factors through the finite cyclotomic group. -/
theorem cusp_action_eq_of_determinant_eq {σ τ : GaloisGroup}
    (same : cuspDeterminant N σ = cuspDeterminant N τ) (v : GeometricPlace N) (pole : v.ord (geometricJ N) < 0) :
    arithmeticGalois (x1FunctionField N) σ • v = arithmeticGalois (x1FunctionField N) τ • v := by
  obtain ⟨g, rfl⟩ := exists_fourierCuspPlace N v pole
  obtain ⟨h, move⟩ := exists_determinant_lift (NeZero.ne N) (cuspDeterminant N σ) g
  exact (fourierCuspPlace_galois N σ move).trans (fourierCuspPlace_galois N τ (same ▸ move)).symm

end OggCES.J1.Cuspidal

namespace OggCES.J1.Forgetful
open AlgebraicCurve ModularCurve
variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "φ" => forgetfulMap N
local notation "integ" => forgetful_integral N

private theorem restrict_intertwines {K A B : Type*} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B]
    (ι : A →ₐ[K] B) (integral : ι.toRingHom.IsIntegral)
    (g : SemilinearAut K A) (h : SemilinearAut K B) (compat : SemilinearAut.IntertwinesAlong ι.toRingHom g h)
    (w : Place K B) : (h • w).restrictAlong ι integral = g • w.restrictAlong ι integral := by
  apply Place.ext
  ext x
  change ι x ∈ (h • w).toValuationSubring ↔ x ∈ (g • w.restrictAlong ι integral).toValuationSubring
  rw [SemilinearAut.smul_toValuationSubring, SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  exact Iff.of_eq (congrArg (· ∈ w.toValuationSubring) (compat.inv x))

/-- Restriction of a place along X₁(N) → X₀(N) commutes with arithmetic Galois. -/
theorem restrict_place_galois (σ : Cuspidal.GaloisGroup) (w : Cuspidal.GeometricPlace N) :
    (arithmeticGalois (x1FunctionField N) σ • w).restrictAlong φ integ =
      arithmeticGalois (modularFunctionFieldFull N) σ • w.restrictAlong φ integ := by
  exact restrict_intertwines φ integ _ _ (P2MW.S_ModularCurve_JH_exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq.ModularCurve.intertwines_arith
    (modularFunctionFieldFull N) (x1FunctionField N) φ (coe_inclusionBar C (field_inclusion N)) σ) w

/-- At arbitrary level the arithmetic action on geometric cusps of X₀(N)
factors through the same cyclotomic character as the action on X₁(N). -/
theorem pole_action_eq_of_determinant_eq {σ τ : Cuspidal.GaloisGroup}
    (same : Cuspidal.cuspDeterminant N σ = Cuspidal.cuspDeterminant N τ)
    (v : Place C (modularFunctionFieldBar N)) (pole : v.ord (CharPModel.jBar N) < 0) :
    arithmeticGalois (modularFunctionFieldFull N) σ • v = arithmeticGalois (modularFunctionFieldFull N) τ • v := by
  obtain ⟨w, rfl⟩ := Place.restrictAlong_surjective φ integ (finite_and_degree_dvd N).1 (forgetful_separable N) v
  have positive : 0 < w.ramificationIndexAlong φ := by
    let := algebraAlong φ
    have := isIntegral_along φ integ
    exact w.ramificationIndex_pos (F := ↥(modularFunctionFieldBar N))
  have upstairs : w.ord (Cuspidal.geometricJ N) < 0 := by
    rw [← forgetful_j, w.ord_restrictAlong φ integ]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast positive) pole
  rw [← restrict_place_galois, ← restrict_place_galois, Cuspidal.cusp_action_eq_of_determinant_eq N same w upstairs]

end OggCES.J1.Forgetful
