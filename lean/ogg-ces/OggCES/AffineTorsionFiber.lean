module

public import OggCES.OddAffineSchemeReduction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The fiber over the identity of an affine homomorphism of group schemes. -/

@[expose] public section
noncomputable section

namespace OggCES.AffineGroupReduction

open CategoryTheory AlgebraicGeometry Scheme MonObj GrpObj Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

universe u

variable {S : Scheme.{u}} {G H : Grp (Over S)}

/-- Multiplication by n as a morphism of commutative group schemes. -/
def powerMap (G : Grp (Over S)) [IsCommMonObj G.X] (n : ℕ) : G ⟶ G :=
  Grp.homMk'' ((𝟙 G.X)^n)
    (by simp [MonObj.comp_pow,one_eq_one])
    (by simp [MonObj.comp_pow,MonObj.mul_eq_mul,MonObj.comp_mul,mul_pow])

@[simp] theorem powerMap_section {T : Over S} [IsCommMonObj G.X] (n : ℕ) (x : T ⟶ G.X) :
    x ≫ (powerMap G n).hom.hom = x ^ n := by
  change x ≫ (𝟙 G.X)^n = _
  simp [MonObj.comp_pow]

/-- Identity homomorphism from the trivial group. -/
def identitySection (G : Grp (Over S)) : Grp.trivial (Over S) ⟶ G := 0

@[simp] theorem identitySection_hom (G : Grp (Over S)) :
    (identitySection G).hom.hom = 1 := rfl

/-- Group-scheme kernel, formed as the geometric fiber over the identity section. -/
abbrev identityFiber (f : G ⟶ H) : Grp (Over S) := pullback f (identitySection H)

abbrev fiberInclusion (f : G ⟶ H) : identityFiber f ⟶ G := pullback.fst _ _
abbrev fiberToBase (f : G ⟶ H) : identityFiber f ⟶ Grp.trivial (Over S) := pullback.snd _ _

theorem fiber_cartesian (f : G ⟶ H) :
    IsPullback (fiberInclusion f).hom.hom (fiberToBase f).hom.hom
      f.hom.hom (identitySection H).hom.hom :=
  (IsPullback.of_hasPullback f (identitySection H)).map (Grp.forget (Over S))

instance fiberInclusion_mono (f : G ⟶ H) : Mono (fiberInclusion f).hom.hom :=
  IsTerminal.mono_from isTerminalTensorUnit _ |> (fiber_cartesian f).mono_fst_of_mono

instance fiber_affine [IsAffine S] (f : G ⟶ H) [IsAffineHom f.hom.hom.left] :
    IsAffine (identityFiber f).X.left := by
  let h := (fiber_cartesian f).map (Over.forget S)
  let _ : IsAffine ((Over.forget S).obj (Grp.trivial (Over S)).toMon.X) := (inferInstance : IsAffine S)
  let _ : IsAffineHom ((Over.forget S).map f.hom.hom) := (inferInstance : IsAffineHom f.hom.hom.left)
  exact IsAffine.of_isPullback h.flip

theorem exists_fiber_lift {f : G ⟶ H} {T : Over S} (x : T ⟶ G.X)
    (hx : x ≫ f.hom.hom = 1) :
    ∃ y : T ⟶ (identityFiber f).X, y ≫ (fiberInclusion f).hom.hom = x := by
  let h := fiber_cartesian f
  have eqn : x ≫ f.hom.hom = toUnit T ≫ (identitySection H).hom.hom := by
    exact hx.trans (MonObj.comp_one (M := H.X) (toUnit T)).symm
  exact ⟨h.lift x (toUnit T) eqn,h.lift_fst _ _ _⟩

end OggCES.AffineGroupReduction
