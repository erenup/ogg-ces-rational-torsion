import OggCES.DyadicCurveNormalization
import Theorems.Thm_ModularCurve_IgusaScheme_isIntegral
import Theorems.Thm_AlgebraicCurve_TwoChartIntegralModel_isIntegrallyClosed_stalk

/-! # The dyadic normalization criterion on the actual integral modular curve -/

noncomputable section
open CategoryTheory AlgebraicGeometry OggCES.DyadicCover
namespace ModularCurve.IgusaScheme

set_option backward.isDefEq.respectTransparency.types false in
/-- The function field of the integral model in the two modular charts has
characteristic zero. This uses the embedding of the finite chart ring into
the field of rational Fourier expansions. -/
theorem functionField_charZero (N p : ℕ) [NeZero N] [Fact p.Prime] :
    let := isIntegral N p
    CharZero (ModularCurve.IgusaScheme N p).functionField := by
  let := isIntegral N p
  let X := ModularCurve.IgusaScheme N p
  let U := chartFinOpen N p
  have inside (x : XFin N p) : ιFin N p x ∈ U := ⟨x,rfl⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty (XFin N p))
  have : Nonempty U := ⟨⟨_, inside x⟩⟩
  have : IsDomain Γ(X,U) := IsIntegral.component_integral U
  let φ := ((ιFin N p).appLE U ⊤ (fun x _ ↦ inside x) ≫
    (Scheme.ΓSpecIso (CommRingCat.of (chartAlgFin N p))).hom).hom
  have : CharZero Γ(X,U) := φ.charZero
  have : IsFractionRing Γ(X,U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U
    (isAffineOpen_chartFinOpen N p)
  exact charZero_of_injective_algebraMap (IsFractionRing.injective Γ(X,U) X.functionField)

set_option backward.isDefEq.respectTransparency.types false in
/-- Local dyadic square charts on the integral model of X₀(N) give a finite
étale normalization of the model in the corresponding quadratic algebra. -/
theorem finite_etale_dyadic_normalization (N : ℕ) [NeZero N] :
    let := isIntegral N 2
    ∀ (g : (ModularCurve.IgusaScheme N 2).functionField) {ι : Type}
      (V : ι → (ModularCurve.IgusaScheme N 2).affineOpens),
      (⨆ i, (V i : (ModularCurve.IgusaScheme N 2).Opens)) = ⊤ →
      (∀ i, HasSquareChart g (V i)) →
      IsFinite (genericMap g).fromNormalization ∧ Etale (genericMap g).fromNormalization := by
  intro integral g ι V cover charts
  have : CharZero (ModularCurve.IgusaScheme N 2).functionField := functionField_charZero N 2
  apply finite_etale_normalization _ g V cover charts
  exact fun x ↦ AlgebraicCurve.TwoChartIntegralModel.isIntegrallyClosed_stalk
    (↥(GaloisRep.ratLocalizedAt 2)) (↥(modularFunctionFieldFull N)) (jFull N) x

end ModularCurve.IgusaScheme

