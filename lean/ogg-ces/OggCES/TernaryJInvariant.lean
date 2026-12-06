import OggCES.FourierPatternSquareTwist
import OggCES.UpstreamCuspidalClasses

/-! # The cube root of the normalized unit of the modular invariant at three -/

noncomputable section
namespace OggCES.J0.JFourier
open PowerSeries IntegralFourier

/-- The integral cube root of qj from Lemma j3(b). -/
def cubeRootUnitSeries : PowerSeries ℤ := e4 * EulerRoot.product (fun _ ↦ (-8 : ℤ))

theorem cubeRootUnitSeries_constant : constantCoeff cubeRootUnitSeries = 1 := by
  rw [cubeRootUnitSeries,map_mul,EulerRoot.constantCoeff_product,mul_one]
  simp [e4,← coeff_zero_eq_constantCoeff_apply]

theorem cubeRootUnitSeries_cube : cubeRootUnitSeries^3 = unitSeries := by
  rw [cubeRootUnitSeries,mul_pow,← EulerRoot.product_nsmul,unitSeries]
  rfl

end OggCES.J0.JFourier

namespace OggCES.J0.RationalFourier
open IntegralFourier ModularCurve Weierstrass PowerSeries JFourier

variable (N : ℕ) [NeZero N]
local notation "F₀" => modularFunctionFieldFull N

/-- The nonzero modular invariant in the rational function field of X₀(N). -/
def jInvariantUnit : F₀ˣ := Units.mk0 (UpstreamModular.rationalJ N)
  (fun h ↦ jq_ne_zero (congrArg (fun t : F₀ ↦ t.val) h))

/-- At every positive level the explicit integral Fourier cube root of qj
specializes to the cube root of its canonical 3-adic unit. -/
theorem jInvariant_unitPart_cube :
    let z := Units.map (fourierFraction N 3).toMonoidHom (jInvariantUnit N)
    (PowerSeries.map (Int.castRingHom ℤ_[3]) cubeRootUnitSeries)^3 = (unitPart z).val ∧
      rationalPattern N 3 (.ofMul (jInvariantUnit N)) = 0 := by
  intro z
  have jmem : IntegralFourier.j ∈ jField N := by
    simpa only [substitute_one] using jField_generator one_ne_zero (one_dvd N)
  let x : jField N := ⟨IntegralFourier.j,jmem⟩
  have jx : fieldEquiv N x = (jInvariantUnit N).val := Subtype.ext (laurent_j)
  let φ := PowerSeries.map (Int.castRingHom ℤ_[3])
  let V := φ unitSeries
  have hV : constantCoeff V = 1 := by
    change constantCoeff (PowerSeries.map _ unitSeries) = _
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,unitSeries_constant,map_one]
  have invertible : IsUnit V := PowerSeries.isUnit_iff_constantCoeff.mpr (hV ▸ isUnit_one)
  let u := invertible.unit
  have uv : u.val = V := invertible.unit_spec
  have unit1 : constantCoeff u.val = 1 := uv ▸ hV
  let i := algebraMap (Series 3) (Frac 3)
  have value : z = parameter 3 ^ (-1 : ℤ) * Units.map i.toMonoidHom u := by
    apply Units.ext
    change specialize ℤ_[3] (((fieldEquiv N).symm (jInvariantUnit N).val).val) = _
    rw [← jx,RingEquiv.symm_apply_apply]
    change specialize ℤ_[3] IntegralFourier.j = _
    rw [integral_fraction,map_div₀,specialize_series,specialize_series,PowerSeries.map_X]
    change i V / i X = (parameter 3 ^ (-1 : ℤ) : (Frac 3)ˣ).val * i u.val
    rw [uv,zpow_neg_one,Units.val_inv_eq_inv_val]
    exact div_eq_inv_mul _ _
  have normalized : (unitPart z).val = V := (congrArg Units.val
    ((congrArg unitPart value).trans (unitPart_laurent (-1) u unit1))).trans uv
  have cube : (φ cubeRootUnitSeries)^3 = (unitPart z).val :=
    (map_pow φ _ 3).symm.trans ((congrArg φ cubeRootUnitSeries_cube).trans normalized.symm)
  have one : constantCoeff (φ cubeRootUnitSeries) = 1 := by
    change constantCoeff (PowerSeries.map _ cubeRootUnitSeries) = _
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,cubeRootUnitSeries_constant,map_one]
  exact ⟨cube,(EulerRoot.padic_root_iff_pattern_zero 3 _ (constant_unitPart z)).mp ⟨_,one,cube⟩⟩

end OggCES.J0.RationalFourier
