import OggCES.GeometricDivisorLineClass
import OggCES.ModularGeometricFieldCompatibility
import OggCES.ModularCartierField

/-! # Fourier pullback to the actual geometric fibre with its place model -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve TopologicalSpace
open OggCES.GenericFibre OggCES.J0.CurveCartier
namespace ModularCurve.JZeroNeronObjectAtP.LevelModel
open IgusaScheme
variable {N p : ℕ} [NeZero N] [Fact p.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}
local notation "F₀" => modularFunctionFieldFull N
local notation "Xint" => ModularCurve.IgusaScheme N p
local instance : IsIntegral Xint := IgusaScheme.isIntegral N p

/-- The first projection from the place model on the geometric fibre. -/
abbrev geometricFibreProjection (M : LevelModel N p A) : M.geometricFibreModel.C ⟶ Xint :=
  pullback.fst (igusaTo N p) (genPt p)

set_option backward.isDefEq.respectTransparency.types false in
theorem geometricFibreProjection_genericPoint (M : LevelModel N p A) :
    M.geometricFibreProjection (genericPoint M.geometricFibreModel.C) = genericPoint Xint := by
  have : Flat M.geometricFibreProjection := by
    change Flat (pullback.fst (igusaTo N p) (genPt p))
    exact MorphismProperty.pullback_fst _ _ (flat_geometric_generic_point p)
  exact genericPoint_image M.geometricFibreProjection

private theorem genericHom_congr {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {f g : Y ⟶ X} (e : f = g) (hf : f (genericPoint Y) = genericPoint X)
    (hg : g (genericPoint Y) = genericPoint X) (z : X.functionField) :
    genericHom f hf z = genericHom g hg z := by subst g; rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- For the geometric fibre carrying the explicit point ideals, the
pullback sends every rational Fourier function to its coefficient extension. -/
theorem exists_fourier_equiv_geometricFibre (M : LevelModel N p A) :
    ∃ φ : ↥F₀ ≃+* (Xint).functionField,
      (∀ r : baseRing p, φ (algebraMap (baseRing p) F₀ r) = SemistableModel.baseToFunctionField (igusaTo N p) r) ∧
      ∀ u : F₀, (rationalPullback M.geometricFibreProjection M.geometricFibreProjection_genericPoint).hom (φ u) =
        M.geometricFibreModel.ffEquiv (rationalFunctionHom F₀ u) := by
  obtain ⟨φ,_,hbase,geom⟩ := M.exists_fourier_equiv_geometric_pullback
  refine ⟨φ,hbase,?_⟩
  intro u
  let e := asIso M.eeta₀
  have : IsIntegral (pullback (igusaTo N p) (genPt p)) := M.geometricFibreModel.isIntegral
  have η : e.inv (genericPoint M.geometricFibreModel.C) = genericPoint M.Meta₀.C := genericPoint_eq_of_isOpenImmersion e.inv
  have factor : e.inv ≫ M.geometricProjection = M.geometricFibreProjection := by
    change e.inv ≫ e.hom ≫ pullback.fst (igusaTo N p) (genPt p) = pullback.fst (igusaTo N p) (genPt p)
    rw [e.inv_hom_id_assoc]
  let h := (congrArg M.geometricProjection η).trans M.geometricProjection_genericPoint
  calc
    _ = genericHom (e.inv ≫ M.geometricProjection) h (φ u) :=
      genericHom_congr factor.symm M.geometricFibreProjection_genericPoint h (φ u)
    _ = genericHom e.inv η (genericHom M.geometricProjection M.geometricProjection_genericPoint (φ u)) :=
      genericHom_comp e.inv M.geometricProjection η M.geometricProjection_genericPoint _
    _ = genericHom e.inv η (M.Meta₀.ffEquiv (rationalFunctionHom F₀ u)) := congrArg (genericHom e.inv η) (geom u)
    _ = _ := rfl

end ModularCurve.JZeroNeronObjectAtP.LevelModel
