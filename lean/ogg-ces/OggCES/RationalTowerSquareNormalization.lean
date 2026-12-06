import OggCES.TowerFiniteCoefficientOrbit
import OggCES.TowerInteriorValuations
import OggCES.OrbitRootNormalization

/-! # Rational coefficients of a square root after constant normalization -/

noncomputable section
namespace OggCES.J0.CongruenceFourier
open UpperHalfPlane

/-- If the square has rational Fourier coefficients, division by a nonzero
leading coefficient gives rational Fourier coefficients at the original width. -/
theorem normalize_rational_square (y : tower) (ny : y ≠ 0)
    (fixed : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ (y.val^2) = y.val^2) :
    ∃ c : algebraicConstants, (c : ℂ) ≠ 0 ∧
      ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ (y / (constantGenerator c).value).val =
        (y / (constantGenerator c).value).val := by
  let i := y.val.order
  let c := towerCoefficient y i
  have nc : (c : ℂ) ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr (fun e ↦ ny (Subtype.ext e))
  refine ⟨c, nc, fun σ ↦ ?_⟩
  have square : (coefficientEquiv σ y.val)^2 = y.val^2 := by rw [← map_pow, fixed]
  have act : coefficientEquiv σ (HahnSeries.C (c : ℂ)) = HahnSeries.C (σ (c : ℂ)) :=
    HahnSeries.map_single (Γ := ℚ) (a := 0) (r := (c : ℂ)) σ.toRingHom.toZeroHom
  change coefficientEquiv σ (y.val / (constantGenerator c).value.val) = y.val / (constantGenerator c).value.val
  rw [constantGenerator_val, map_div₀, act]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with h | h
  · have hc : σ (c : ℂ) = (c : ℂ) := congrArg (fun t : PuiseuxAmbient ↦ t.coeff i) h
    rw [h, hc]
  · have hc : σ (c : ℂ) = -(c : ℂ) := congrArg (fun t : PuiseuxAmbient ↦ t.coeff i) h
    rw [h, hc, map_neg]
    exact neg_div_neg_eq y.val (HahnSeries.C (c : ℂ))

theorem tower_constant_ne_zero {c : algebraicConstants} (nc : (c : ℂ) ≠ 0) :
    (constantGenerator c).value ≠ 0 := fun e ↦ nc (HahnSeries.C_injective ((constantGenerator_val c).symm.trans
      ((congrArg Subtype.val e).trans (map_zero HahnSeries.C).symm)))

theorem interior_valuation_constant (c : algebraicConstants) (nc : (c : ℂ) ≠ 0) (z : ℍ) :
    towerValuation z (constantGenerator c).value = 1 := by
  rw [towerValuation_generator]
  change DiscCenter.expNegOrder (meromorphicOrderAt (fun _ : ℂ ↦ (c : ℂ)) (z : ℂ)) = 1
  rw [meromorphicOrderAt_const, if_neg nc, ← WithTop.coe_zero, DiscCenter.expNegOrder_coe,
    neg_zero, WithZero.exp_zero]

end OggCES.J0.CongruenceFourier

