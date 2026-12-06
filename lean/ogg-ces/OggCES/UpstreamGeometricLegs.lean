import OggCES.UpstreamGeometricFieldLegs
import OggCES.UpstreamJacobianGalois

/-! Constant extension and Galois covariance of both Hecke field embeddings. -/

section
noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve ModularCurve GlobalTate FourierGalois
variable (N r : ℕ) [NeZero N] [NeZero r]
local notation "hN" => NeZero.ne N
local notation "hr" => NeZero.ne r
local notation "big" => Nat.mul_ne_zero hr hN

theorem compare_geometricBeta (k : Type) [Field k] [CharZero k]
    (x : laurentBaseChange k (modularFunctionFieldFull N)) :
    IntermediateField.equivOfEq (geometric_level k N r) (heckeBetaBar k N r x) =
      geometricBeta k N r (fieldEquiv k N x) := by
  change _ = IntermediateField.equivOfEq (geometric_level k N r)
    (heckeBetaBar k N r ((fieldEquiv k N).symm ((fieldEquiv k N) x)))
  rw [AlgEquiv.symm_apply_apply]

attribute [local instance] CompactChart.fieldAlgebra

private theorem liftConstant_value (n : ℕ) (hn : n ≠ 0) (σ : Gal(Constants/ℚ))
    (x : field Constants n hn) :
    (liftConstant n hn σ x).val = FourierGalois.act Constants σ.toRingEquiv x.val := rfl

theorem geometricAlpha_lift (σ : Gal(Constants/ℚ)) (x : field Constants N hN) :
    geometricAlpha Constants N r (liftConstant N hN σ x) =
      liftConstant (r*N) big σ (geometricAlpha Constants N r x) := by
  apply Subtype.ext
  exact (geometricAlpha_coe Constants N r (liftConstant N hN σ x)).trans
    ((liftConstant_value N hN σ x).trans
      ((congrArg (FourierGalois.act Constants σ.toRingEquiv)
        (geometricAlpha_coe Constants N r x).symm).trans
        (liftConstant_value (r*N) big σ (geometricAlpha Constants N r x)).symm))

theorem geometricBeta_lift (σ : Gal(Constants/ℚ)) (x : field Constants N hN) :
    geometricBeta Constants N r (liftConstant N hN σ x) =
      liftConstant (r*N) big σ (geometricBeta Constants N r x) := by
  apply Subtype.ext
  exact (coeffMap_qExpand σ.toRingHom r x.val).symm

theorem geometricAlpha_semilinear (σ : Gal(Constants/ℚ)) (x : field Constants N hN) :
    geometricAlpha Constants N r ((coefficientSemilinear N σ).val.1 x) =
      (coefficientSemilinear (r*N) σ).val.1 (geometricAlpha Constants N r x) :=
  geometricAlpha_lift N r σ x

theorem geometricBeta_semilinear (σ : Gal(Constants/ℚ)) (x : field Constants N hN) :
    geometricBeta Constants N r ((coefficientSemilinear N σ).val.1 x) =
      (coefficientSemilinear (r*N) σ).val.1 (geometricBeta Constants N r x) :=
  geometricBeta_lift N r σ x

end OggCES.J0.UpstreamModular
