import OggCES.GammaOneDyadicThickening
import OggCES.DyadicModelSquareCharts
import OggCES.ValuativeSquareCharts
import OggCES.FourierVerticalDVR
import OggCES.GammaOneLocalExpansion
import OggCES.RationalLocalPadicComparison
import Theorems.Thm_GaloisRep_isLocalization_ratLocalizedAt

/-! # Vertical Fourier congruences from square charts on the good curve X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction.DyadicModel

open CategoryTheory AlgebraicGeometry AlgebraicCurve ModularCurve OggCES.J1.Cuspidal
open OggCES.J0 OggCES.J0.DyadicFourier OggCES.AffineGroupReduction OggCES.DyadicCover OggCES.DyadicPicard
open scoped MonoidalCategory
variable (N : ℕ) [NeZero N]
local notation "Xint" => integralCurve N 2
local notation "Rloc" => GaloisRep.ratLocalizedAt 2
local notation "Fone" => x1FunctionField N
local notation "Kq" => Weierstrass.Frac 2
local instance : IsIntegral Xint := integralCurve_integral N 2

set_option backward.isDefEq.respectTransparency.types false in
/-- A square-trivial line with trivial special fibre supplies square charts
for one scalar twist of the same meromorphic section radicand on X₁(N). -/
theorem section_radicand_square_charts (good : ¬ 2 ∣ N) (L : (Xint).Modules)
    (line : Scheme.Modules.IsInvertible L) (pairing : Nonempty (L ⊗ L ≅ 𝟙_ _))
    (special : Nonempty ((Scheme.Modules.pullback (primeProjection N)).obj L ≅ 𝟙_ _)) :
    ∃ (d : SectionRadicand L) (c : Rlocˣ),
      HasLocalSquareCharts (SemistableModel.baseToFunctionField (integralCurveMap N 2) (c⁻¹).val * d.radicand.val) := by
  obtain ⟨d,c,eqn⟩ := square_coefficients_mod_four N good L line pairing special
  refine ⟨d,c,local_square_charts_of_mod_four (integralCurveMap N 2) d.cover d.coefficient
    d.radicand d.meromorphic c ?_⟩
  intro i
  obtain ⟨b,e⟩ := eqn i
  exact ⟨b,congrArg Units.val e⟩

/-- Transport a square chart through a chosen function-field identification
and then evaluate at a valuation ring over the same base. -/
private theorem evaluate_chart {X : Scheme.{0}} [IsIntegral X] {B T F K : Type}
    [CommRing B] [CommRing T] [IsDomain T] [ValuationRing T]
    [Field F] [Field K] [Algebra T K] [IsFractionRing T K]
    (f : X ⟶ Spec (CommRingCat.of B)) [IsProper f] (φ : F ≃+* X.functionField)
    (P : F →+* K) (σ : B →+* T)
    (commute : (P.comp φ.symm.toRingHom).comp (SemistableModel.baseToFunctionField f) = (algebraMap T K).comp σ)
    (y : Fˣ) (charts : HasLocalSquareCharts (φ y.val)) :
    ∃ (h : Fˣ) (w : T), IsUnit (1+4*w) ∧ P (y.val/h.val^2) = 1+4*algebraMap T K w := by
  let τ := P.comp φ.symm.toRingHom
  obtain ⟨t,w,unit,eqn⟩ := charts.at_valuation_ring f τ σ commute
  let h := Units.map φ.symm.toMonoidHom t
  refine ⟨h,w,unit,?_⟩
  have source : τ (φ y.val) = P y.val := congrArg P (φ.symm_apply_apply _)
  change τ (φ y.val) = (P h.val)^2 * (1+4*algebraMap T K w) at eqn
  rw [source] at eqn
  rw [map_div₀,map_pow]
  exact (div_eq_iff (pow_ne_zero _ ((map_ne_zero P).mpr h.ne_zero))).mpr (eqn.trans (mul_comm _ _))

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1200000 in
/-- A square chart at the valuative centre gives a rational square factor
and a congruence in the vertical valuation ring of ℤ₂[[q]]. -/
theorem fourier_vertical_from_square_charts (good : ¬ 2 ∣ N)
    (φ : Fone ≃+* (Xint).functionField) (y : Foneˣ) (charts : HasLocalSquareCharts (φ y.val)) :
    ∃ (h : Foneˣ) (w : localRing), IsUnit (1+4*w) ∧
      (localFourierUnit N 2 (y/h^2)).val = 1+4*algebraMap localRing Kq w := by
  let := GaloisRep.isLocalization_ratLocalizedAt (p := 2) Nat.prime_two
  let := vertical_localRing_isDiscreteValuationRing
  let : IsProper (integralCurveMap N 2) := (integralCurve_good N 2 good).1
  let σ : Rloc →+* localRing := (algebraMap Series localRing).comp (PowerSeries.C.comp (localToPadic 2 Rloc))
  let P : Fone →+* Kq := (IntegralFourier.specialize ℤ_[2]).comp (Fourier.fraction N)
  have commute : (P.comp φ.symm.toRingHom).comp (SemistableModel.baseToFunctionField (integralCurveMap N 2)) =
      (algebraMap localRing Kq).comp σ := rationalLocal_ringHom_ext 2 Rloc _ _
  obtain ⟨h,w,unit,eqn⟩ := evaluate_chart (integralCurveMap N 2) φ P σ commute y charts
  refine ⟨h,w,unit,?_⟩
  change P (y/h^2).val = _
  simpa only [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val] using eqn

end OggCES.J1.GoodReduction.DyadicModel
