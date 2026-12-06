import Definitions.Def_ModularCurve_JZeroNeronObjectAtP_LevelModel
import OggCES.CartierDominantPullback
import Theorems.Thm_GaloisRep_isFractionRing_ratLocalizedAt
import Theorems.Thm_ModularCurve_IgusaScheme_isIntegral

/-! # Generic points and function fields under geometric generic base change -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace OggCES
namespace GenericFibre
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

/-- A flat map between nonempty integral schemes sends the generic point to
the generic point. Generalizing the generic point of the source suffices. -/
theorem genericPoint_image (f : Y ⟶ X) [Flat f] : f (genericPoint Y) = genericPoint X := by
  obtain ⟨y,hy,he⟩ := Flat.generalizingMap f (genericPoint_specializes (f (genericPoint Y)))
  have ey : y = genericPoint Y := (hy.antisymm (genericPoint_specializes y)).eq
  simpa only [ey] using he

/-- Pullback on rational functions computed by the map of generic stalks. -/
abbrev rationalPullback (f : Y ⟶ X) (h : f (genericPoint Y) = genericPoint X) :
    X.functionField ⟶ Y.functionField :=
  CommRingCat.ofHom (J0.CurveCartier.genericHom f h)

/-- Pullback of a meromorphic germ is computed by pulling back its regular
representative on any open neighbourhood of the generic point. -/
theorem germ_rationalPullback (f : Y ⟶ X) (h : f (genericPoint Y) = genericPoint X)
    (U : X.Opens) (η : genericPoint X ∈ U) :
    X.presheaf.germ U (genericPoint X) η ≫ rationalPullback f h =
      f.app U ≫ Y.presheaf.germ (f ⁻¹ᵁ U) (genericPoint Y) (show f (genericPoint Y) ∈ U from h ▸ η) := by
  change X.presheaf.germ U (genericPoint X) η ≫
    (X.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap (genericPoint Y)) = _
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes]
  exact f.germ_stalkMap U (genericPoint Y) _

end GenericFibre
end OggCES

namespace ModularCurve.JZeroNeronObjectAtP
local notation "Qbar" => AlgebraicClosure ℚ
variable {N p : ℕ} [NeZero N] [Fact p.Prime] {A : ValuationSubring Qbar}

theorem flat_geometric_generic_point (p : ℕ) : Flat (genPt p) := by
  let := GaloisRep.isFractionRing_ratLocalizedAt p
  let : Module.Flat (baseRing p) ℚ := IsLocalization.flat ℚ (nonZeroDivisors (baseRing p))
  apply Flat.SpecMap_iff.mpr
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans (baseRing p) ℚ Qbar)

/-- The comparison map in the modular Jacobian model to the integral curve. -/
abbrev LevelModel.geometricProjection (M : LevelModel N p A) :=
  M.eeta₀ ≫ pullback.fst (IgusaScheme.igusaTo N p) (genPt p)

instance (M : LevelModel N p A) : Flat M.geometricProjection := by
  let := flat_geometric_generic_point p
  dsimp only [LevelModel.geometricProjection]
  infer_instance

local instance : IsIntegral (ModularCurve.IgusaScheme N p) := IgusaScheme.isIntegral N p

/-- The algebraic closure of the rational generic fibre maps its generic
point to that of the actual integral modular curve at every prime. -/
theorem LevelModel.geometricProjection_genericPoint (M : LevelModel N p A) :
    M.geometricProjection (genericPoint M.Meta₀.C) = genericPoint (ModularCurve.IgusaScheme N p) :=
  OggCES.GenericFibre.genericPoint_image M.geometricProjection

end ModularCurve.JZeroNeronObjectAtP
