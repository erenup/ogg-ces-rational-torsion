import OggCES.CompactLinePicard
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Filtered.Final

/-! Line bundles from the field of constants, pulled back along an actual
scheme morphism. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable {X : Scheme.{0}} {M : X.Modules}

def RankOneAtlas.globalIso (L : RankOneAtlas M) (i : X) (all : L.chart i=⊤) :
    SheafOfModules.unit X.ringCatSheaf ≅ M := by
  have covers (U : X.Opens) : U ≤ L.chart i := all ▸ le_top
  let e : SheafOfModules.unit X.ringCatSheaf ⟶ M :=
    { val :=
      { app := fun U ↦ ModuleCat.ofHom (L.basis i U.unop (covers U.unop)).toLinearMap
        naturality := fun j ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ (L.naturality i j.unop _ s).symm } }
  let _ : IsIso e := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (L.basis i U _).bijective
  exact asIso e

/-- A module sheaf on the spectrum of a field which is locally free of
rank one is globally isomorphic to its structure sheaf. -/
def RankOneAtlas.fieldIso {k : Type} [Field k]
    {P : (Spec (CommRingCat.of k)).Modules} (L : RankOneAtlas P) :
    SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf ≅ P := by
  let i : Spec (CommRingCat.of k) := (⊥ : PrimeSpectrum k)
  apply L.globalIso i
  apply top_unique
  intro x _
  exact (Subsingleton.elim i x) ▸ L.mem_chart i

/-- Pulling back the structure sheaf along a morphism of schemes. -/
def pullUnit {Y : Scheme.{0}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  letI : (Opens.map f.base).Final := Functor.final_of_exists_of_isFiltered _
    (fun U ↦ ⟨⊤,⟨homOfLE (show U ≤ ⊤ from le_top)⟩⟩)
    (fun {_ V} _ _ ↦ ⟨V,𝟙 _,Subsingleton.elim _ _⟩)
  let iso := @asIso _ _ _ _ _ (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
    (F:=Opens.map f.base) (S:=Y.ringCatSheaf) (R:=X.ringCatSheaf) f.toRingCatSheafHom)
  exact iso

/-- Every actual pullback of a line bundle from the field to its curve
is trivial as a sheaf of modules. -/
def pullFieldLine {k : Type} [Field k] (π : X ⟶ Spec (CommRingCat.of k))
    (L : LineBundle (Spec (CommRingCat.of k))) :
    (Scheme.Modules.pullback π).obj L.val ≅ SheafOfModules.unit X.ringCatSheaf :=
  (Scheme.Modules.pullback π).mapIso L.property.some.fieldIso.symm ≪≫ pullUnit π

/-- The trivial rank-one sheaf with its global section one as basis. -/
def unitAtlas (X : Scheme.{0}) : RankOneAtlas (SheafOfModules.unit X.ringCatSheaf) where
  chart _ := ⊤
  mem_chart _ := trivial
  basis _ U _ := LinearEquiv.refl Γ(X,U) _
  naturality _ _ _ _ _ _ := rfl

def bundlePoint [IsIntegral X] (L : LineBundle X) : Picard X := Quotient.mk _ L

/-- Line bundle classes of the spectrum of a field form the trivial group. -/
instance fieldPicard_subsingleton (k : Type) [Field k] : Subsingleton (Picard (Spec (CommRingCat.of k))) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b (fun u v ↦ Quotient.sound
    ⟨u.property.some.fieldIso.symm ≪≫ v.property.some.fieldIso⟩)⟩

end OggCES.J0.CurveCartier
