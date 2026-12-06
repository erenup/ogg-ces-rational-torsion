import OggCES.RationalLocalPadicComparison
import OggCES.GeometricGenericFibreMap
import Theorems.Thm_GaloisRep_isDiscreteValuationRing_ratLocalizedAt
import Theorems.Thm_GaloisRep_isLocalization_ratLocalizedAt
import Theorems.Thm_ModularCurve_IgusaScheme_isProper_and_smooth_and_geometricallyIntegral
import Theorems.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing
import Mathlib.RingTheory.Flat.TorsionFree

/-! # The modular curve after base change to the p-adic integers -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OggCES.AffineGroupReduction
local prefix:max "↧" => CommRingCat.of
namespace ModularCurve.IgusaScheme
open JZeroNeronObjectAtP
variable (N p : ℕ) [NeZero N] [Fact p.Prime]

/-- The morphism Spec ℤₚ → Spec ℤ₍ₚ₎ induced by the natural embedding. -/
def padicBaseMap : Spec ↧ℤ_[p] ⟶ base p := by
  let := GaloisRep.isLocalization_ratLocalizedAt (p := p) Fact.out
  exact Spec.map (CommRingCat.ofHom (localToPadic p (baseRing p)))

/-- The actual curve over the p-adic integers. -/
abbrev padicModel := pullback (igusaTo N p) (padicBaseMap p)

abbrev padicProjection : padicModel N p ⟶ ModularCurve.IgusaScheme N p :=
  pullback.fst (igusaTo N p) (padicBaseMap p)

abbrev padicStructure : padicModel N p ⟶ Spec ↧ℤ_[p] :=
  pullback.snd (igusaTo N p) (padicBaseMap p)

/-- Flatness of completion at p, proved from torsion-freeness over the
discrete valuation ring ℤ₍ₚ₎. -/
theorem flat_padicBaseMap : Flat (padicBaseMap p) := by
  let := GaloisRep.isLocalization_ratLocalizedAt (p := p) Fact.out
  let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt p Fact.out
  let := GaloisRep.isFractionRing_ratLocalizedAt p
  let φ := localToPadic p (baseRing p)
  let : Algebra (baseRing p) ℤ_[p] := φ.toAlgebra
  have inj : Function.Injective φ := by
    have h := localToPadic_generic p (baseRing p)
    have injComp : Function.Injective ((algebraMap ℤ_[p] ℚ_[p]).comp φ) := by
      rw [show (algebraMap ℤ_[p] ℚ_[p]).comp φ = _ from h]
      exact (algebraMap ℚ ℚ_[p]).injective.comp (IsFractionRing.injective (baseRing p) ℚ)
    exact fun _ _ e ↦ injComp (congrArg (algebraMap ℤ_[p] ℚ_[p]) e)
  have : Module.IsTorsionFree (baseRing p) ℤ_[p] := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  apply Flat.SpecMap_iff.mpr
  exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (baseRing p) ℤ_[p])

set_option backward.isDefEq.respectTransparency.types false in
/-- At a good prime the completed curve is smooth, geometrically integral
and proper over ℤₚ. Its total space is integral and every stalk is normal. -/
theorem padicModel_good_reduction (good : ¬ p ∣ N) :
    IsProper (padicStructure N p) ∧ SmoothOfRelativeDimension 1 (padicStructure N p) ∧
    GeometricallyIntegral (padicStructure N p) ∧ IsIntegral (padicModel N p) ∧
    ∀ x : padicModel N p, IsIntegrallyClosed ((padicModel N p).presheaf.stalk x) := by
  obtain ⟨hp,hs,hg⟩ := isProper_and_smooth_and_geometricallyIntegral N p good
  have proper : IsProper (padicStructure N p) := by dsimp only [padicStructure]; infer_instance
  have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) := smoothOfRelativeDimension_isStableUnderBaseChange 1
  have smooth : SmoothOfRelativeDimension 1 (padicStructure N p) :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) (igusaTo N p) (padicBaseMap p) hs
  have geom : GeometricallyIntegral (padicStructure N p) := by dsimp only [padicStructure]; infer_instance
  have smoothMap := SmoothOfRelativeDimension.smooth 1 (padicStructure N p)
  refine ⟨proper,smooth,geom,GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (padicStructure N p),?_⟩
  exact fun x ↦ (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing ℤ_[p] (padicStructure N p) x).2

/-- The geometric map on the completed total space gives a pullback of
rational functions along the map of generic stalks. -/
theorem padicProjection_genericPoint (good : ¬ p ∣ N) :
    let _ := (padicModel_good_reduction N p good).2.2.2.1
    let _ := isIntegral N p
    padicProjection N p (genericPoint (padicModel N p)) = genericPoint (ModularCurve.IgusaScheme N p) := by
  intro integral localIntegral
  have := flat_padicBaseMap p
  have flat : Flat (padicProjection N p) := by dsimp only [padicProjection]; infer_instance
  exact OggCES.GenericFibre.genericPoint_image (padicProjection N p)

end ModularCurve.IgusaScheme

