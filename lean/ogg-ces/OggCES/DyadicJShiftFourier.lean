import OggCES.FourierPatternSquareTwist
import OggCES.CubicRationalFactors
import OggCES.SupportedPatternInduction

/-! # The integral Fourier square root of q(j−1728) -/

noncomputable section
namespace OggCES.J0.JFourier
open PowerSeries IntegralFourier

/-- The Taylor series E₆(q)∏(1−qⁿ)⁻¹² has integral coefficients and belongs
to the normalized units at the cusp at infinity. -/
def squareRootUnitSeries : PowerSeries ℤ := e6 * EulerRoot.product (fun _ ↦ (-12:ℤ))

theorem squareRootUnitSeries_constant : constantCoeff squareRootUnitSeries = 1 := by
  rw [squareRootUnitSeries,map_mul,EulerRoot.constantCoeff_product,mul_one]
  simp [e6,← coeff_zero_eq_constantCoeff_apply]

theorem squareRootUnitSeries_sq :
    squareRootUnitSeries^2 = e6^2 * EulerRoot.product (fun _ ↦ (-24:ℤ)) := by
  rw [squareRootUnitSeries,mul_pow,← EulerRoot.product_nsmul]
  rfl

/-- The exact Fourier identity q(j−1728)=(E₆∏(1−qⁿ)⁻¹²)² in the integral
power-series fraction field. -/
theorem j_minus_1728_fraction : IntegralFourier.j - 1728 =
    algebraMap _ IntegralFourier.K (squareRootUnitSeries^2) /
      algebraMap (PowerSeries ℤ) IntegralFourier.K X := by
  let i := algebraMap (PowerSeries ℤ) K
  let P := EulerRoot.product (fun _ ↦ (-24:ℤ))
  have hi := IsFractionRing.injective (PowerSeries ℤ) K
  have nx : i X ≠ 0 := (map_ne_zero_iff _ hi).mpr X_ne_zero
  have na : e4 ≠ 0 := by
    intro h
    have c := congrArg (coeff 0) h
    simp [e4] at c
  have np : P ≠ 0 := by
    intro h
    have c := congrArg constantCoeff h
    simp [P,EulerRoot.constantCoeff_product] at c
  have nA : i (e4^3) ≠ 0 := (map_ne_zero_iff _ hi).mpr (pow_ne_zero _ na)
  have nP : i P ≠ 0 := (map_ne_zero_iff _ hi).mpr np
  have frac : (1728:K)*i (e4^3)/i (e4^3-e6^2) = i (e4^3)*i P/i X := by
    simpa only [IntegralFourier.j,unitSeries,map_mul] using integral_fraction
  have nd : i (e4^3-e6^2) ≠ 0 := by
    intro h
    rw [h,div_zero] at frac
    exact (div_ne_zero (mul_ne_zero nA nP) nx) frac.symm
  have rel := (div_eq_div_iff nd nx).mp frac
  have delta : (1728:K)*i X = i P*i (e4^3-e6^2) := by
    apply mul_left_cancel₀ nA
    linear_combination rel
  rw [integral_fraction,unitSeries,map_mul,squareRootUnitSeries_sq,map_mul]
  change i (e4^3)*i P/i X - 1728 = i (e6^2)*i P/i X
  apply (eq_div_iff nx).mpr
  rw [sub_mul,div_mul_cancel₀ _ nx,delta,map_sub]
  ring

theorem j_minus_1728_ne_zero : IntegralFourier.j - 1728 ≠ 0 := by
  have hi := IsFractionRing.injective (PowerSeries ℤ) K
  have root : squareRootUnitSeries ≠ 0 := fun h ↦ by
    simpa only [h,map_zero,zero_ne_one] using squareRootUnitSeries_constant
  rw [j_minus_1728_fraction]
  exact div_ne_zero ((map_ne_zero_iff _ hi).mpr (pow_ne_zero _ root)) ((map_ne_zero_iff _ hi).mpr X_ne_zero)

end OggCES.J0.JFourier

namespace OggCES.J0.DyadicCharacter
open IntegralFourier CubicCharacter FourierDivisor CongruenceFourier Weierstrass PowerSeries JFourier PadicDisc

/-- The rational function j−1728 as an element of the multiplicative group,
written in the additive notation used for divisors and Euler exponents. -/
def jMinus1728 (N : ℕ) : Functions N := Additive.ofMul (Units.mk0 (rationalJ N - 1728)
  (fun h ↦ j_minus_1728_ne_zero (congrArg (fun t : jField N ↦ t.val) h)))

/-- The integral square root specializes to the square root of the canonical
2-adic unit at any level. All the mod-two Euler exponents consequently vanish. -/
theorem j_minus_1728_unitPart_square (N : ℕ) :
    let z := ((padic 2).comp (fourier N) (jMinus1728 N)).toMul
    (PowerSeries.map (Int.castRingHom ℤ_[2]) squareRootUnitSeries)^2 = (unitPart z).val ∧
      rationalFourierPattern 2 N (jMinus1728 N) = 0 := by
  intro z
  let φ := PowerSeries.map (Int.castRingHom ℤ_[2])
  let V := φ (squareRootUnitSeries^2)
  have hV : constantCoeff V = 1 := by
    change constantCoeff (PowerSeries.map _ (squareRootUnitSeries^2)) = _
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,map_pow,squareRootUnitSeries_constant,one_pow,map_one]
  have invertible : IsUnit V := PowerSeries.isUnit_iff_constantCoeff.mpr (hV ▸ isUnit_one)
  let u := invertible.unit
  have uv : u.val = V := invertible.unit_spec
  have unit1 : constantCoeff u.val = 1 := uv ▸ hV
  let i := algebraMap (Series 2) (Frac 2)
  have value : z = parameter 2 ^ (-1:ℤ) * Units.map i.toMonoidHom u := by
    apply Units.ext
    change specialize ℤ_[2] (IntegralFourier.j-1728) = _
    rw [j_minus_1728_fraction,map_div₀,specialize_series,specialize_series,PowerSeries.map_X]
    change i V/i X = (parameter 2 ^ (-1:ℤ) : (Frac 2)ˣ).val * i u.val
    rw [uv,zpow_neg_one,Units.val_inv_eq_inv_val]
    exact div_eq_inv_mul _ _
  have normalized : (unitPart z).val = V := (congrArg Units.val
    ((congrArg unitPart value).trans (unitPart_laurent (-1) u unit1))).trans uv
  have square : (φ squareRootUnitSeries)^2 = (unitPart z).val :=
    (map_pow φ _ 2).symm.trans normalized.symm
  have one : constantCoeff (φ squareRootUnitSeries) = 1 := by
    change constantCoeff (PowerSeries.map _ squareRootUnitSeries) = _
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,squareRootUnitSeries_constant,map_one]
  exact ⟨square,(EulerRoot.padic_root_iff_pattern_zero 2 _ (constant_unitPart z)).mp ⟨_,one,square⟩⟩

end OggCES.J0.DyadicCharacter
