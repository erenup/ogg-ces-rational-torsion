import OggCES.GammaOneIntegralJacobian
import OggCES.GammaOneTateAlgebraicSupport
import Theorems.Thm_GaloisRep_isFractionRing_ratLocalizedAt
import Theorems.Thm_AlgebraicCurve_TwoChartIntegralModel_isIntegral
import Theorems.Thm_AlgebraicCurve_TwoChartIntegralModel_isFractionRing_chartAlg
import Theorems.Thm_AlgebraicCurve_TwoChartIntegralModel_exists_ringEquiv_functionField_apply_eq_algebraMap_germ_iotaFin

/-! # The Fourier field of the integral two-chart model of X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open ModularCurve AlgebraicCurve AlgebraicGeometry CategoryTheory TopologicalSpace OggCES.J1.Cuspidal

set_option quotPrecheck false
variable (N r : ℕ) [NeZero N]
local notation "Rloc" => ↥(GaloisRep.ratLocalizedAt r)
local notation "Fone" => ↥(x1FunctionField N)
local notation "jone" => rationalCoordinate N

theorem rational_coordinate_ne_zero : jone ≠ 0 := by
  intro h
  exact geometricJ_ne_zero N ((rationalCoordinate_geometric N).symm.trans (by rw [h,map_zero]))

local instance : Fact (jone ≠ 0) := ⟨rational_coordinate_ne_zero N⟩
abbrev integralCurve := TwoChartIntegralModel Rloc Fone jone

theorem integralCurve_integral : IsIntegral (integralCurve N r) := TwoChartIntegralModel.isIntegral _ _ _

local notation "Xint" => integralCurve N r
local notation "Bfin" => ↥(TwoChartIntegralModel.chartAlgFin Rloc Fone jone)
local notation "ιfin" => TwoChartIntegralModel.ιFin Rloc Fone jone
local instance : IsIntegral Xint := integralCurve_integral N r

/-- Finiteness over the rational j-line is independent of the chosen
rational algebra structure on the Fourier field. -/
theorem finite_over_coordinate (A : Algebra ℚ Fone) :
    letI : Algebra ℚ Fone := A
    FiniteDimensional (IntermediateField.adjoin ℚ ({jone} : Set Fone)) Fone := by
  have eqn : A = (x1FunctionField N).toSubalgebra.algebra := Subsingleton.elim _ _
  subst A
  exact finite_over_rationalCoordinate N

/-- The field of fractions of the finite j-chart is the full Fourier field. -/
theorem finite_chart_fraction_ring : IsFractionRing Bfin Fone := by
  let := GaloisRep.isFractionRing_ratLocalizedAt r
  let : FiniteDimensional (IntermediateField.adjoin ℚ ({jone} : Set Fone)) Fone := finite_over_coordinate N inferInstance
  let : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ ({jone} : Set Fone)) Fone := Algebra.IsAlgebraic.of_finite _ _
  exact TwoChartIntegralModel.isFractionRing_chartAlg Rloc ℚ Fone {jone}

abbrev finiteOpen := ιfin ''ᵁ ⊤
abbrev finiteSection : Bfin →+* Γ(Xint,finiteOpen N r) :=
  (((ιfin).appIso ⊤).inv.hom).comp (Scheme.ΓSpecIso (CommRingCat.of Bfin)).inv.hom

instance : Nonempty (Scheme.Opens.toScheme (finiteOpen N r)) :=
  let y : TwoChartIntegralModel.XFin Rloc Fone jone := (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum Bfin)
  ⟨⟨(ιfin).base y,y,trivial,rfl⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The identification of the two fields sends the integral finite-chart
coordinates to their germs and agrees with the structure map on every
element of the dyadic or odd local base. -/
theorem exists_integral_model_field :
    ∃ φ : Fone ≃+* (Xint).functionField,
      (∀ b : Bfin, φ (b:Fone) = ((Xint).germToFunctionField (finiteOpen N r)).hom (finiteSection N r b)) ∧
      ∀ a : Rloc, φ (algebraMap Rloc Fone a) = SemistableModel.baseToFunctionField (integralCurveMap N r) a := by
  have : IsIntegral (TwoChartIntegralModel Rloc Fone jone) := integralCurve_integral N r
  obtain ⟨φ,fin,base⟩ := TwoChartIntegralModel.exists_ringEquiv_functionField_apply_eq_algebraMap_germ_iotaFin
    Rloc Fone jone (finite_chart_fraction_ring N r)
  refine ⟨φ,?_,base⟩
  let y : TwoChartIntegralModel.XFin Rloc Fone jone := (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum Bfin)
  intro b
  refine (fin y b).trans ?_
  change (((Xint).presheaf.germ (finiteOpen N r) ((ιfin).base y) ⟨y,trivial,rfl⟩ ≫
    (Xint).presheaf.stalkSpecializes _).hom (finiteSection N r b)) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes]

end OggCES.J1.GoodReduction
