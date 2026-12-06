module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.Galois.Infinite

/-! Descent of a geometric point fixed by the whole Galois group. -/
@[expose] public section
noncomputable section

local prefix:max "↧" => CommRingCat.of

namespace OggCES.J0
open CategoryTheory AlgebraicGeometry

/-- A Galois-fixed geometric point of a scheme descends to the ground field. -/
theorem exists_point_of_galois_fixed {k K : Type u} [Field k] [Field K] [Algebra k K]
    [IsGalois k K] {X : Scheme.{u}} (z : Spec ↧K ⟶ X)
    (fixed : ∀ σ : K ≃ₐ[k] K, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z = z) :
    ∃ x : Spec ↧k ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x = z := by
  obtain ⟨⟨P, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective z
  have invariant (σ : K ≃ₐ[k] K) : φ ≫ CommRingCat.ofHom σ.toRingHom = φ := by
    rw [← Spec.map_inj, Spec.map_comp, ← cancel_mono (X.fromSpecResidueField P), Category.assoc]
    exact fixed σ
  have preimage (a : X.residueField P) : ∃ b : k, algebraMap k K b = φ a := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (φ a)).mpr
    intro σ
    exact congrArg (fun g : X.residueField P ⟶ ↧K => g a) (invariant σ)
  choose f hf using preimage
  let ψ : X.residueField P →+* k :=
    { toFun := f
      map_zero' := (algebraMap k K).injective (by rw [hf, map_zero, map_zero])
      map_one' := (algebraMap k K).injective (by rw [hf, map_one, map_one])
      map_add' := fun a b => (algebraMap k K).injective (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun a b => (algebraMap k K).injective (by rw [hf, map_mul, map_mul, hf, hf]) }
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecResidueField P, ?_⟩
  change _ = Spec.map φ ≫ X.fromSpecResidueField P
  rw [← Spec.map_comp_assoc]
  congr 2
  ext a
  exact hf a

/-- Extending the field of a scheme point is injective. -/
theorem baseChange_fieldPoint_injective {k K : Type u} [Field k] [Field K] (i : k →+* K)
    (X : Scheme.{u}) : Function.Injective (fun x : Spec ↧k ⟶ X =>
      Spec.map (CommRingCat.ofHom i) ≫ x) := by
  intro x y h
  obtain ⟨⟨P, f⟩, rfl⟩ := (Scheme.SpecToEquivOfField k X).symm.surjective x
  obtain ⟨⟨Q, g⟩, rfl⟩ := (Scheme.SpecToEquivOfField k X).symm.surjective y
  have eqv : (⟨P, f ≫ CommRingCat.ofHom i⟩ : Σ x : X, X.residueField x ⟶ ↧K) =
      ⟨Q, g ≫ CommRingCat.ofHom i⟩ := by
    apply (Scheme.SpecToEquivOfField K X).symm.injective
    simpa only [Scheme.SpecToEquivOfField_symm_apply, Spec.map_comp, Category.assoc] using h
  obtain ⟨e,eqn⟩ := Scheme.SpecToEquivOfField_eq_iff.mp eqv
  change P = Q at e
  subst Q
  have fg : f = g := by
    ext a
    apply i.injective
    simpa using congrArg (fun z : X.residueField P ⟶ ↧K => z a) eqn
  rw [fg]

/-- Descent to a point over a prescribed base scheme, with uniqueness. -/
theorem existsUnique_overPoint_of_galois_fixed {k K : Type u} [Field k] [Field K] [Algebra k K]
    [IsGalois k K] {S X : Scheme.{u}} (f : X ⟶ S) (u : Spec ↧k ⟶ S)
    (z : Spec ↧K ⟶ X) (overBase : z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ u)
    (fixed : ∀ σ : K ≃ₐ[k] K, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z = z) :
    ∃! x : Spec ↧k ⟶ X, x ≫ f = u ∧
      Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x = z := by
  obtain ⟨x, hx⟩ := exists_point_of_galois_fixed z fixed
  refine ⟨x, ⟨?_, hx⟩, fun y hy => baseChange_fieldPoint_injective (algebraMap k K) X (hy.2.trans hx.symm)⟩
  apply baseChange_fieldPoint_injective (algebraMap k K) S
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hx).trans overBase)

end OggCES.J0
