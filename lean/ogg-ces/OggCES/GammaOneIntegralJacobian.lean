import OggCES.GammaOneFourierPlaceOrders
import OggCES.GammaOneArithmeticCusp
import Theorems.Thm_ModularCurve_isProper_and_smooth_and_geometricallyIntegral_twoChartIntegralModel_qExpFunctionFieldC_of_not_dvd
import Theorems.Thm_ModularCurve_exists_algHom_chartAlgInf_ratLocalizedAt_apply_eq_coeff_zero
import Theorems.Thm_AlgebraicGeometry_SmoothProperCurve_exists_finiteMapData_le_isUnit
import Theorems.Thm_AlgebraicGeometry_SmoothProperCurve_exists_polynomial_isUnit_aeval_imp_etale_levelSet
import Theorems.Thm_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isDiscreteValuationRing
import Theorems.Thm_AlgebraicGeometry_RelPicard_exists_abelJacobi_of_representsRelSubPic
import Theorems.Thm_GaloisRep_isDiscreteValuationRing_ratLocalizedAt

/-! # The relative Picard scheme of the good integral model of X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open ModularCurve CongruenceSubgroup AlgebraicCurve AlgebraicGeometry CategoryTheory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RelPicard OggCES.J1.Cuspidal

variable (N r : ℕ) [NeZero N] [Fact r.Prime]
local notation "R" => GaloisRep.ratLocalizedAt r
local notation "F" => x1FunctionField N
local notation "j" => rationalCoordinate N

private theorem coord_ne_zero : j ≠ 0 := by
  intro h
  exact geometricJ_ne_zero N ((rationalCoordinate_geometric N).symm.trans (by rw [h,map_zero]))

local instance : Fact (j ≠ 0) := ⟨coord_ne_zero N⟩

/-- The two-chart integral model in the rational Fourier function field. -/
abbrev integralCurveMap := TwoChartIntegralModel.toBase R F j

theorem integralCurve_good (good : ¬ r ∣ N) :
    IsProper (integralCurveMap N r) ∧ SmoothOfRelativeDimension 1 (integralCurveMap N r) ∧
      GeometricallyIntegral (integralCurveMap N r) :=
  @isProper_and_smooth_and_geometricallyIntegral_twoChartIntegralModel_qExpFunctionFieldC_of_not_dvd
    N _ (Gamma1 N) le_rfl (Gamma1_in_Gamma0 N) r _ good j ⟨coord_ne_zero N⟩ rfl

/-- Fourier evaluation at q=0 sends every element of the chart at infinity into the local integers. -/
theorem exists_infinity_evaluation :
    ∃ φ : ↥(TwoChartIntegralModel.chartAlgInf R F j) →ₐ[R] R,
      ∀ b, (∀ i : ℤ, i < 0 → ((b.val : F) : LaurentSeries ℚ).coeff i = 0) ∧
        ((φ b : R) : ℚ) = ((b.val : F) : LaurentSeries ℚ).coeff 0 := by
  apply exists_algHom_chartAlgInf_ratLocalizedAt_apply_eq_coeff_zero (x1FunctionField N) r j
  intro i hi
  apply HahnSeries.coeff_eq_zero_of_lt_order
  have nz : jqModC ℚ ≠ 0 := by
    intro e
    have o := order_jqModC ℚ
    rw [e,HahnSeries.order_zero] at o
    omega
  have eqn := HahnSeries.order_mul nz (inv_ne_zero nz)
  rw [mul_inv_cancel₀ nz,HahnSeries.order_one,order_jqModC] at eqn
  change i < ((jqModC ℚ)⁻¹).order
  omega

/-- The integral section specified by the constant Fourier coefficient. -/
def integralInfinity : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (integralCurveMap N r) := by
  let φ := (exists_infinity_evaluation N r).choose
  have hcomp : φ.toRingHom.comp (algebraMap R ↥(TwoChartIntegralModel.chartAlgInf R F j)) = RingHom.id R := by
    ext x
    simp
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ TwoChartIntegralModel.ιInf R F j,?_⟩
  rw [Category.assoc,TwoChartIntegralModel.ιInf_toBase,← Spec.map_comp,← CommRingCat.ofHom_comp,hcomp]
  simp

/-- The rigidified relative degree-zero Picard functor is represented over
the local integers, by a smooth proper group scheme with geometrically connected
fibres. The Abel–Jacobi morphism sends the integral cusp to the zero section. -/
theorem exists_integral_relative_picard (good : ¬ r ∣ N) :
    ∃ D : RelativePic0Designation R (integralCurveMap N r),
      Nonempty (RepresentsRelSubPic (integralCurveMap N r) (integralInfinity N r)
        (algEquivZeroCut (integralCurveMap N r) (integralInfinity N r)) D) ∧
      Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase ∧
      ∃ aj : SchemeHomOver (integralCurveMap N r) D.toBase, (integralInfinity N r).1 ≫ aj.1 = D.zeroSection := by
  let c := integralCurveMap N r
  let ε := integralInfinity N r
  obtain ⟨proper,smooth,integral⟩ := integralCurve_good N r good
  let : IsProper c := proper
  let : SmoothOfRelativeDimension 1 c := smooth
  let : GeometricallyIntegral c := integral
  let : IsDiscreteValuationRing R := GaloisRep.isDiscreteValuationRing_ratLocalizedAt r Fact.out
  have maps (k : ℕ) : ∃ U : SmoothProperCurve.FiniteMapData c ε, k ≤ U.m ∧ U.LevelSetsGenericallyEtale := by
    obtain ⟨U,le,unit⟩ := SmoothProperCurve.exists_finiteMapData_le_isUnit R c ε k
    exact ⟨U,le,SmoothProperCurve.exists_polynomial_isUnit_aeval_imp_etale_levelSet R c ε U.U
      U.isAffineOpen_U U.mem_U_iff U.f U.m unit U.levelSet_free⟩
  obtain ⟨D,⟨rep⟩,sm,pr,gc⟩ :=
    exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isDiscreteValuationRing R c ε maps
  obtain ⟨aj,haj,_⟩ := exists_abelJacobi_of_representsRelSubPic R c ε D rep
  exact ⟨D,⟨rep⟩,sm,pr,gc,aj,haj⟩

end OggCES.J1.GoodReduction

