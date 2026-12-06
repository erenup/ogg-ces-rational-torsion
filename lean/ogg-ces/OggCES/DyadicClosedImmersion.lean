import OggCES.DyadicRelativeClosure
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # The closed immersion of the multiplicative subgroup in the integral group scheme -/

noncomputable section
local prefix:max "↧" => CommRingCat.of
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian WithConv
open OggCES.AffineGroupReduction

namespace OggCES.DyadicClosure

variable {R : Type} [CommRing R] {J : Scheme.{0}} {f : J ⟶ Spec ↧R}

/-- The relative point given by precomposition with the map on spectra of
an algebra homomorphism. -/
def affinePull {B T : Type} [CommRing B] [Algebra R B] [CommRing T] [Algebra R T]
    (j : SchemeHomOver (affineBase R B) f) (a : B →ₐ[R] T) :
    SchemeHomOver (affineBase R T) f :=
  ⟨Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j.1, by
    rw [Category.assoc, j.2, ← Spec.map_comp]
    congr 1
    ext r
    exact a.commutes r⟩

private theorem mono_of_affine_points {B : Type} [CommRing B] [Algebra R B]
    (j : SchemeHomOver (affineBase R B) f)
    (inj : ∀ (T : Type) [CommRing T] [Algebra R T],
      Function.Injective (affinePull (T := T) j)) : Mono j.1 := by
  have affine (T : CommRingCat) (a b : Spec T ⟶ Spec ↧B) (eqn : a ≫ j.1 = b ≫ j.1) : a = b := by
    obtain ⟨u, rfl⟩ := Spec.map_surjective a
    obtain ⟨v, rfl⟩ := Spec.map_surjective b
    have base : CommRingCat.ofHom (algebraMap R B) ≫ u = CommRingCat.ofHom (algebraMap R B) ≫ v := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp]
      simpa only [Category.assoc, j.2] using congrArg (fun g ↦ g ≫ f) eqn
    let := (u.hom.comp (algebraMap R B)).toAlgebra
    let u' : B →ₐ[R] T := { u.hom with commutes' := fun _ ↦ rfl }
    let v' : B →ₐ[R] T := { v.hom with commutes' := fun r ↦
      (congrArg (fun a : ↧R ⟶ T ↦ a.hom r) base).symm }
    have h : u' = v' := inj T (Subtype.ext eqn)
    exact congrArg (fun a : B →ₐ[R] T ↦ Spec.map (CommRingCat.ofHom a.toRingHom)) h
  constructor
  intro Z a b h
  apply Z.affineCover.hom_ext a b
  intro i
  let U := Z.affineCover.X i
  let u := Z.affineCover.f i
  apply (cancel_epi U.isoSpec.inv).mp
  rw [← Category.assoc, ← Category.assoc]
  exact affine _ _ _ (by simp only [Category.assoc, h])

/-- The character group of the diagonalizable group scheme μ₂ is ℤ/2. -/
abbrev MuTwoRing (R : Type) [CommRing R] := MonoidAlgebra R (Multiplicative (ZMod 2))

/-- A closed immersion of μ₂ into the kernel of multiplication by two,
as a group homomorphism on every affine test scheme, with the two specified
geometric generic points. -/
def HasMuTwoImmersion (F : Type) [Field F] [Algebra R F] (L : RelativeGroupLaw R f)
    (q : Spec ↧F ⟶ J) : Prop :=
  ∃ i : L.torsionSubset (affineBase R (MuTwoRing R)) 2,
    IsClosedImmersion i.val.1 ∧
    (∀ (T : Type) [CommRing T] [Algebra R T] (u v : WithConv (MuTwoRing R →ₐ[R] T)),
      affinePull i.val (u * v).ofConv = L.mul _ (affinePull i.val u.ofConv) (affinePull i.val v.ofConv)) ∧
    ∀ y : L.torsionSubset (affineBase R F) 2,
      (∃ a : MuTwoRing R →ₐ[R] F, affinePull i.val a = y.val) ↔ y.val = L.one _ ∨ y.val.1 = q

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- A quotient in the relative torsion coordinates gives a closed immersion
of schemes into the separated ambient group, with its full group law. -/
theorem HasMuTwoClosure.closedImmersion {F : Type} [Field F] [Algebra R F]
    {L : RelativeGroupLaw R f} [IsSeparated f] {p : SchemeHomOver (affineBase R R) f}
    (closure : HasMuTwoClosure F L p) : HasMuTwoImmersion F L (affineBase R F ≫ p.1) := by
  obtain ⟨H, hR, hH, finH, _, _, C, π, surj, image⟩ := closure
  let πa : H →ₐ[R] MuTwoRing R := π
  let i := C.points (MuTwoRing R) (toConv πa)
  have eval (T : Type) [CommRing T] [Algebra R T] (a : MuTwoRing R →ₐ[R] T) :
      (C.points T (toConv (a.comp πa))).val = affinePull i.val a :=
    Subtype.ext (C.natural _ _ a (toConv πa))
  have mon : Mono i.val.1 := by
    apply mono_of_affine_points
    intro T _ _ u v huv
    have h := (C.points T).injective (Subtype.ext ((eval T u).trans (huv.trans (eval T v).symm)))
    apply AlgHom.ext
    intro t
    obtain ⟨b, rfl⟩ := surj t
    exact congrArg (fun a : WithConv (H →ₐ[R] T) ↦ a b) h
  have muFinite : Module.Finite R (MuTwoRing R) := Module.Finite.of_surjective πa.toLinearMap surj
  have finiteMap : (algebraMap R (MuTwoRing R)).Finite := RingHom.finite_algebraMap.mpr muFinite
  have finite : IsFinite (i.val.1 ≫ f) := by
    rw [i.val.2]
    exact (IsFinite.SpecMap_iff _).mpr finiteMap
  refine ⟨i, (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨IsFinite.of_comp _ f, mon⟩, ?_, ?_⟩
  · intro T _ _ u v
    rw [← eval, ← eval, ← eval, ← C.mul]
    apply congrArg (fun a ↦ (C.points T a).val)
    exact WithConv.ext (AlgHom.convMul_comp_bialgHom_distrib u v π)
  · intro y
    let v := (C.points F).symm y
    have hv : C.points F v = y := (C.points F).apply_symm_apply _
    rw [← hv]
    refine Iff.trans ?_ (image v)
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, congrArg WithConv.ofConv ((C.points F).injective (Subtype.ext ((eval F a).trans ha)))⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, (eval F a).symm.trans ?_⟩
      exact congrArg (fun b ↦ (C.points F b).val) (WithConv.ext ha)

end OggCES.DyadicClosure

