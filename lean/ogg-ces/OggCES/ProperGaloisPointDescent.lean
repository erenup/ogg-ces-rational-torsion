module

public import OggCES.GaloisFixedSchemePoint
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! Unique integral representatives of Galois-fixed points of a proper scheme
over a valuation ring, and faithfulness of the geometric generic restriction. -/

@[expose] public section
noncomputable section

local prefix:max "↧" => CommRingCat.of

namespace OggCES.J0
open CategoryTheory AlgebraicGeometry

universe u
variable {R k K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
  [Field k] [Algebra R k] [IsFractionRing R k] [Field K] [Algebra k K]

/-- The valuative criterion extends a point over the fraction field of a valuation ring. -/
theorem proper_valuation_extension {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (s : Spec ↧R ⟶ S) (x : Spec ↧k ⟶ X)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R k)) ≫ s) :
    ∃! z : Spec ↧R ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap R k)) ≫ z = x ∧ z ≫ f = s := by
  let sq : ValuativeCommSq f := { R := R, K := k, i₁ := x, i₂ := s, commSq := ⟨hx⟩ }
  have hp : IsProper f := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  let u := (hp.1.1.1 sq).some
  refine ⟨u.default.l, ⟨u.default.fac_left, u.default.fac_right⟩, ?_⟩
  rintro z ⟨hz, hf⟩
  let lift : sq.commSq.LiftStruct := ⟨z, hz, hf⟩
  exact congrArg CommSq.LiftStruct.l (u.uniq lift)

/-- For proper schemes, integral sections are distinguished by their geometric generic points. -/
theorem proper_valuation_extension_ext {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (s : Spec ↧R ⟶ S) (x y : Spec ↧R ⟶ X) (hx : x ≫ f = s) (hy : y ≫ f = s)
    (same : Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R k)) ≫ x =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R k)) ≫ y) : x = y := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R k))
  have eqn : i ≫ x = i ≫ y := baseChange_fieldPoint_injective (algebraMap k K) X same
  exact (proper_valuation_extension f s (i ≫ x) (by rw [Category.assoc, hx])).unique
    ⟨rfl, hx⟩ ⟨eqn.symm, hy⟩

/-- A Galois-fixed geometric generic point extends uniquely to the valuation ring
when the structure morphism is proper. -/
theorem proper_integral_point_of_galois_fixed [IsGalois k K] {S X : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] (s : Spec ↧R ⟶ S) (z : Spec ↧K ⟶ X)
    (overBase : z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R k)) ≫ s)
    (fixed : ∀ σ : K ≃ₐ[k] K, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z = z) :
    ∃! x : Spec ↧R ⟶ X, x ≫ f = s ∧ Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R k)) ≫ x = z := by
  obtain ⟨q, ⟨hq, hz⟩, _⟩ := existsUnique_overPoint_of_galois_fixed f _ z overBase fixed
  obtain ⟨x, ⟨e, h⟩, _⟩ := proper_valuation_extension f s q hq
  have e' : Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R k)) ≫ x = z := by rw [e,hz]
  exact ⟨x, ⟨h, e'⟩, fun y hy => proper_valuation_extension_ext f s y x hy.1 h (hy.2.trans e'.symm)⟩

end OggCES.J0
