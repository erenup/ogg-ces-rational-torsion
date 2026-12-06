module

public import OggCES.AffineGroupReduction
public import Mathlib.AlgebraicGeometry.Group.Affine

/-! Prime-to-residue-characteristic torsion under specialization of affine group schemes. -/

@[expose] public section
noncomputable section

local prefix:max "↧" => CommRingCat.of

namespace OggCES.AffineGroupReduction

open CategoryTheory AlgebraicGeometry Scheme MonObj GrpObj WithConv
open scoped MonObj

universe u
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]

/-- The base morphism on which sections are restricted. -/
def baseChangeArrow : (Spec ↧D).asOver (Spec ↧R) ⟶ (Spec ↧R).asOver (Spec ↧R) :=
  (Spec.map (CommRingCat.ofHom (Algebra.ofId R D).toRingHom)).asOver (Spec ↧R)

theorem spec_specialize {A : Type u} [CommRing A] [Bialgebra R A]
    (x : WithConv (A →ₐ[R] R)) :
    Spec.mapMulEquiv (specialize (Algebra.ofId R D) x) =
      baseChangeArrow ≫ Spec.mapMulEquiv x := by
  apply Over.OverMorphism.ext
  exact Spec.map_comp (CommRingCat.ofHom x.ofConv.toRingHom)
    (CommRingCat.ofHom (Algebra.ofId R D).toRingHom)

theorem spec_kernel_of_coordinates {A : Type u} [CommRing A] [HopfAlgebra R A]
    (n : ℕ) (lift : ∀ a : WithConv (A →ₐ[R] R), a^n = 1 →
      specialize (Algebra.ofId R D) a = 1 → a = 1)
    (x : (Spec ↧R).asOver (Spec ↧R) ⟶ (Spec ↧A).asOver (Spec ↧R))
    (hx : x ^ n = 1) (hs : baseChangeArrow (D := D) ≫ x = 1) : x = 1 := by
  let e := Spec.mapMulEquiv (R := R) (S := A) (T := R)
  let a := e.symm x
  have ha : e a = x := e.apply_symm_apply x
  have hp : a ^ n = 1 := by
    apply e.injective; rw [map_pow,ha,hx,map_one]
  have hred : specialize (Algebra.ofId R D) a = 1 := by
    apply (Spec.mapMulEquiv (R := R) (S := A) (T := D)).injective
    rw [map_one,spec_specialize]
    change baseChangeArrow ≫ e a = 1
    rw [ha,hs]
  rw [← ha,lift a hp hred,map_one]

variable (G : Grp (Over (Spec ↧R))) [IsAffine G.X.left]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Descent of a result on coordinate Hopf algebras along the affine group scheme equivalence. -/
theorem scheme_kernel_of_coordinates (n : ℕ)
    (lift : ∀ (A : Type u) [CommRing A] [HopfAlgebra R A] (a : WithConv (A →ₐ[R] R)),
      a^n = 1 → specialize (Algebra.ofId R D) a = 1 → a = 1)
    (x : (Spec ↧R).asOver (Spec ↧R) ⟶ G.X) (hx : x ^ n = 1)
    (hs : baseChangeArrow (D := D) ≫ x = 1) : x = 1 := by
  obtain ⟨A,⟨e⟩⟩ := (essImage_hopfSpec (G := G)).mpr inferInstance
  let _ : HopfAlgebra R A.unop := A.unop.hopfAlgebra
  let y := x ≫ e.inv.hom.hom
  have hp : y ^ n = 1 := by rw [← MonObj.pow_comp,hx,MonObj.one_comp]
  have hred : baseChangeArrow (D := D) ≫ y = 1 := by
    dsimp only [y]
    rw [← Category.assoc,hs,MonObj.one_comp]
  have hy := spec_kernel_of_coordinates (A := A.unop) n (lift A.unop) y hp hred
  have canon : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ :=
    congrArg (fun z : G ⟶ G ↦ z.hom.hom) e.inv_hom_id
  calc x = y ≫ e.hom.hom.hom := by simp [y,canon]
       _ = 1 := by rw [hy]; exact MonObj.one_comp e.hom.hom.hom

variable [IsNoetherianRing R] [IsLocalRing R] [Nontrivial D]

theorem spec_kernel {A : Type u} [CommRing A] [HopfAlgebra R A]
    (n : ℕ) (hu : IsUnit (n : R))
    (x : (Spec ↧R).asOver (Spec ↧R) ⟶ (Spec ↧A).asOver (Spec ↧R))
    (hx : x ^ n = 1) (hs : baseChangeArrow (D := D) ≫ x = 1) : x = 1 :=
  spec_kernel_of_coordinates n (local_kernel n hu) x hx hs

/-- For any affine group scheme over a Noetherian local ring,
an n-torsion section specializing to the identity is the identity if n is a unit. -/
theorem scheme_kernel (n : ℕ) (hu : IsUnit (n : R))
    (x : (Spec ↧R).asOver (Spec ↧R) ⟶ G.X) (hx : x ^ n = 1)
    (hs : baseChangeArrow (D := D) ≫ x = 1) : x = 1 :=
  scheme_kernel_of_coordinates G n (fun _ _ _ ↦ local_kernel n hu) x hx hs

/-- Injectivity on n-torsion for the restriction of sections to the residue scheme.
The group scheme may be nonreduced or of infinite type. -/
theorem scheme_injOn [IsCommMonObj G.X] (n : ℕ) (hu : IsUnit (n : R)) :
    Set.InjOn (fun x : (Spec ↧R).asOver (Spec ↧R) ⟶ G.X ↦ baseChangeArrow (D := D) ≫ x)
      {x | x ^ n = 1} := by
  intro x hx y hy he
  change x ^ n = 1 at hx
  change y ^ n = 1 at hy
  change baseChangeArrow (D := D) ≫ x = baseChangeArrow ≫ y at he
  apply div_eq_one.mp
  apply scheme_kernel (D := D) G n hu
  · simp [div_pow,hx,hy]
  · rw [GrpObj.comp_div,he,div_self']

section Padic

variable (p : ℕ) [Fact p.Prime]
local instance : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra

theorem padic_scheme_injOn (G : Grp (Over (Spec ↧ℤ_[p]))) [IsAffine G.X.left]
    [IsCommMonObj G.X] (n : ℕ) (hn : ¬ p ∣ n) :
    Set.InjOn (fun x : (Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X ↦
      baseChangeArrow (D := ZMod p) ≫ x) {x | x ^ n = 1} :=
  scheme_injOn G n (unit_of_not_dvd p n hn)

end Padic

end OggCES.AffineGroupReduction
