import OggCES.DyadicModularNormalization
import Definitions.Def_ModularCurve_JZeroNeronObjectAtP
import Theorems.Thm_GaloisRep_isFractionRing_ratLocalizedAt
import Theorems.Thm_ModularCurve_finiteDimensional_adjoin_jFull_modularFunctionFieldFull
import Theorems.Thm_AlgebraicCurve_TwoChartIntegralModel_isFractionRing_chartAlg
import Theorems.Thm_AlgebraicCurve_TwoChartIntegralModel_exists_ringEquiv_functionField_apply_eq_algebraMap_germ_iotaFin

/-! # The rational Fourier function field on the integral modular curve -/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
namespace ModularCurve.IgusaScheme
open JZeroNeronObjectAtP
local prefix:max "↧" => CommRingCat.of
variable (N p : ℕ) [NeZero N] [Fact p.Prime]
set_option quotPrecheck false
local notation "Xint" => ModularCurve.IgusaScheme N p
local notation "R" => baseRing p
local notation "F" => ↥(modularFunctionFieldFull N)
local notation "B" => ↥(chartAlgFin N p)

abbrev finiteChartOpen := (ιFin N p) ''ᵁ ⊤

/-- The integral finite-chart coordinate as a regular section on the glued curve. -/
abbrev finiteChartSection : B →+* Γ(Xint, finiteChartOpen N p) :=
  (((ιFin N p).appIso ⊤).inv.hom).comp (Scheme.ΓSpecIso ↧B).inv.hom

instance : Nonempty (Scheme.Opens.toScheme (finiteChartOpen N p)) :=
  let y : XFin N p := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B)
  ⟨⟨(ιFin N p).base y,y,trivial,rfl⟩⟩

omit [Fact p.Prime] in
/-- The fraction field of the integral finite chart is the full rational
modular function field, for every positive level and prime. -/
theorem finiteChart_fractionRing : IsFractionRing B F := by
  let := GaloisRep.isFractionRing_ratLocalizedAt p
  let := finiteDimensional_adjoin_jFull_modularFunctionFieldFull N
  exact TwoChartIntegralModel.isFractionRing_chartAlg R ℚ F {jFull N}

local instance : IsIntegral Xint := isIntegral N p

set_option backward.isDefEq.respectTransparency.types false in
/-- The two function fields agree, with the identification pinned both on
finite-chart functions and on all scalars from the arithmetic base. -/
theorem exists_integral_fourier_field_equiv :
    ∃ φ : F ≃+* (Xint).functionField,
      (∀ b : B, φ (b : F) = ((Xint).germToFunctionField (finiteChartOpen N p)).hom (finiteChartSection N p b)) ∧
      (∀ r : R, φ (algebraMap R F r) = SemistableModel.baseToFunctionField (igusaTo N p) r) := by
  have : IsIntegral (TwoChartIntegralModel R F (jFull N)) := isIntegral N p
  obtain ⟨φ,hfin,hbase⟩ := TwoChartIntegralModel.exists_ringEquiv_functionField_apply_eq_algebraMap_germ_iotaFin
    R F (jFull N) (finiteChart_fractionRing N p)
  refine ⟨φ,?_,hbase⟩
  let y : XFin N p := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B)
  intro b
  refine (hfin y b).trans ?_
  change (((Xint).presheaf.germ (finiteChartOpen N p) ((ιFin N p).base y) ⟨y,trivial,rfl⟩ ≫
    (Xint).presheaf.stalkSpecializes _).hom (finiteChartSection N p b)) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes]
  rfl

end ModularCurve.IgusaScheme
