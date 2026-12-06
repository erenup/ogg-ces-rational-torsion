module
public import OggCES.ProperPrimaryReduction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! Odd-primary specialization after base change of a proper group to the p-adic integers. -/
@[expose] public section
noncomputable section

local prefix:max "↧" => CommRingCat.of

namespace OggCES.AffineGroupReduction
open CategoryTheory AlgebraicGeometry Limits MonObj GrpObj
open scoped MonObj CategoryTheory.Obj

universe u

variable {S T : Scheme.{u}} (f : T ⟶ S)

abbrev baseChangedGroup (G : Grp (Over S)) : Grp (Over T) := (Over.pullback f).mapGrp.obj G

instance baseChangedGroup_comm (G : Grp (Over S)) [IsCommMonObj G.X] :
    IsCommMonObj (baseChangedGroup f G).X := by
  change IsCommMonObj ((Over.pullback f).obj G.X)
  infer_instance

instance baseChangedGroup_proper (G : Grp (Over S)) [IsProper G.X.hom] :
    IsProper (baseChangedGroup f G).X.hom := by
  change IsProper (pullback.snd G.X.hom f)
  infer_instance

/-- A morphism of schemes over a fixed base pulls back in a Cartesian square. -/
theorem baseChange_over_map_cartesian {A B : Over S} (v : A ⟶ B) :
    IsPullback (((Over.pullback f).map v).left) (pullback.fst A.hom f)
      (pullback.fst B.hom f) v.left := by
  apply (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback B.hom f).flip ?_).mp
  · change IsPullback (pullback.lift _ _ _ ≫ pullback.snd B.hom f) _ _ _
    rw [pullback.lift_snd, v.w]
    exact (IsPullback.of_hasPullback A.hom f).flip
  · exact pullback.lift_fst _ _ _

/-- Integer multiplication on a group scheme commutes with base change. -/
theorem baseChange_powerMap (G : Grp (Over S)) [IsCommMonObj G.X] (n : ℕ) :
    (Over.pullback f).map (powerMap G n).hom.hom = (powerMap (baseChangedGroup f G) n).hom.hom := by
  let F := Over.pullback f
  have eqn := ((F.homMonoidHom (X := G.X) (M := G.X)).map_pow (𝟙 G.X) n)
  change F.map ((𝟙 G.X) ^ n) = (𝟙 (F.obj G.X)) ^ n
  simpa [Functor.homMonoidHom] using eqn

instance baseChangedGroup_finite_power (G : Grp (Over S)) [IsCommMonObj G.X] (n : ℕ)
    [IsFinite (powerMap G n).hom.hom.left] : IsFinite (powerMap (baseChangedGroup f G) n).hom.hom.left := by
  rw [← baseChange_powerMap]
  exact MorphismProperty.of_isPullback (baseChange_over_map_cartesian f (powerMap G n).hom.hom).flip
    (inferInstance : IsFinite (powerMap G n).hom.hom.left)

/-- The slice adjunction sends the power of a section to the power on the pulled-back group. -/
theorem baseChange_adjunct_pow (G : Grp (Over S)) [IsCommMonObj G.X] {A : Over T}
    (a : (Over.map f).obj A ⟶ G.X) (n : ℕ) :
    (Over.mapPullbackAdj f).homEquiv A G.X (a ^ n) =
      ((Over.mapPullbackAdj f).homEquiv A G.X a) ^ n := by
  rw [← powerMap_section n a, Adjunction.homEquiv_naturality_right, baseChange_powerMap]
  exact powerMap_section (G := baseChangedGroup f G) n ((Over.mapPullbackAdj f).homEquiv _ _ a)

theorem baseChange_adjunct_one (G : Grp (Over S)) [IsCommMonObj G.X] (A : Over T) :
    (Over.mapPullbackAdj f).homEquiv A G.X 1 = 1 := by
  simpa only [pow_zero] using baseChange_adjunct_pow f G (1 : (Over.map f).obj A ⟶ G.X) 0

section Padic

variable (p : ℕ) [Fact p.Prime]
local instance : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
variable {B : Scheme} (s : Spec ↧ℤ_[p] ⟶ B) (G : Grp (Over B)) [IsProper G.X.hom]
  [IsCommMonObj G.X]

/-- On a proper group over any base with finite multiplication by ℓ, two integral
p-adic points with ℓ-primary generic restrictions agree if their reductions agree. -/
theorem baseChange_integral_primary_injective (ℓ : ℕ) (hℓ : ℓ.Prime) (odd : 2 < ℓ)
    [IsFinite (powerMap G ℓ).hom.hom.left]
    (x y : (Over.map s).obj ((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])) ⟶ G.X)
    (hx : ∃ a : ℕ, ((Over.map s).map (baseChangeArrow (D := ℚ_[p])) ≫ x) ^ (ℓ^a) = 1)
    (hy : ∃ b : ℕ, ((Over.map s).map (baseChangeArrow (D := ℚ_[p])) ≫ y) ^ (ℓ^b) = 1)
    (red : (Over.map s).map (baseChangeArrow (D := ZMod p)) ≫ x =
      (Over.map s).map (baseChangeArrow (D := ZMod p)) ≫ y) : x = y := by
  let H := baseChangedGroup s G
  let X := (Over.mapPullbackAdj s).homEquiv _ _ x
  let Y := (Over.mapPullbackAdj s).homEquiv _ _ y
  have toPrimary (z : (Over.map s).obj ((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])) ⟶ G.X)
      (k : ℕ) (hk : ((Over.map s).map (baseChangeArrow (D := ℚ_[p])) ≫ z) ^ (ℓ^k) = 1) :
      (baseChangeArrow (D := ℚ_[p]) ≫ (Over.mapPullbackAdj s).homEquiv _ _ z) ^ (ℓ^k) = 1 := by
    rw [← Adjunction.homEquiv_naturality_left, ← baseChange_adjunct_pow, hk, baseChange_adjunct_one]
  apply ((Over.mapPullbackAdj s).homEquiv _ _).injective
  apply (generic_bijective p H).injective
  apply properReduction_primary p H ℓ hℓ odd
  · obtain ⟨a, ha⟩ := hx
    exact ⟨a, toPrimary x a ha⟩
  · obtain ⟨b, hb⟩ := hy
    exact ⟨b, toPrimary y b hb⟩
  · change properReduction p H (baseChangeArrow (D := ℚ_[p]) ≫ X) =
      properReduction p H (baseChangeArrow (D := ℚ_[p]) ≫ Y)
    rw [properReduction_integral p H X, properReduction_integral p H Y]
    exact ((Over.mapPullbackAdj s).homEquiv_naturality_left _ x).symm.trans
      ((congrArg ((Over.mapPullbackAdj s).homEquiv _ _) red).trans
      ((Over.mapPullbackAdj s).homEquiv_naturality_left _ y))

end Padic
end OggCES.AffineGroupReduction
