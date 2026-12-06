import OggCES.DyadicTorsionClosure
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_torsion_of_isFinite_of_flat_schemeNsmul

/-! # The multiplicative subgroup in the two-torsion of a relative group scheme -/

noncomputable section
namespace OggCES.DyadicClosure

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian WithConv
open OggCES.AffineGroupReduction

local prefix:max "↧" => CommRingCat.of

variable (R : Type) [CommRing R]

/-- The affine test scheme with its structure map to the base. -/
abbrev affineBase (T : Type) [CommRing T] [Algebra R T] :=
  Spec.map (CommRingCat.ofHom (algebraMap R T))

/-- The Hopf algebra representing the group of `n`-torsion sections on affine
test schemes, with compatibility with the group law and every base change. -/
structure TorsionCoordinates {J : Scheme.{0}} {f : J ⟶ Spec ↧R}
    (L : RelativeGroupLaw R f) (n : ℕ) (H : Type) [CommRing H] [HopfAlgebra R H] where
  points : ∀ (T : Type) [CommRing T] [Algebra R T],
    WithConv (H →ₐ[R] T) ≃ L.torsionSubset (affineBase R T) n
  mul : ∀ (T : Type) [CommRing T] [Algebra R T] (a b : WithConv (H →ₐ[R] T)),
    (points T (a * b)).val = L.mul _ (points T a).val (points T b).val
  natural : ∀ (T T' : Type) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (g : T →ₐ[R] T') (a : WithConv (H →ₐ[R] T)),
    (points T' (specialize g a)).val.1 = Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (points T a).val.1

variable {R} {J : Scheme.{0}} {f : J ⟶ Spec ↧R} {L : RelativeGroupLaw R f}
variable {H : Type} [CommRing H] [HopfAlgebra R H] {n : ℕ}

private theorem TorsionCoordinates.one (C : TorsionCoordinates R L n H) (T : Type)
    [CommRing T] [Algebra R T] : (C.points T 1).val = L.one _ := by
  let := L.pointGroup (affineBase R T)
  let g : WithConv (H →ₐ[R] T) →* SchemeHomOver (affineBase R T) f :=
    MonoidHom.mk' (fun x ↦ (C.points T x).val) (C.mul T)
  exact g.map_one

private theorem TorsionCoordinates.square (C : TorsionCoordinates R L 2 H)
    (q : WithConv (H →ₐ[R] R)) : q^2 = 1 := by
  apply (C.points R).injective
  apply Subtype.ext
  rw [pow_two, C.mul, C.one]
  have ht := (C.points R q).property
  change L.nsmul _ (1 + 1) _ = L.one _ at ht
  rwa [L.nsmul_succ, L.nsmul_one_apply] at ht

private theorem powers_of_square {M : Type*} [Monoid M] {x : M} (hx : x^2 = 1) (y : M) :
    y ∈ Submonoid.powers x ↔ y = 1 ∨ y = x := by
  rw [Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨m, rfl⟩
    induction m with
    | zero => exact Or.inl (pow_zero _)
    | succ m ih =>
      rw [pow_succ]
      rcases ih with h | h
      · exact Or.inr (by rw [h, one_mul])
      · exact Or.inl (by rw [h, ← pow_two, hx])
  · rintro (rfl | rfl)
    · exact ⟨0, pow_zero _⟩
    · exact ⟨1, pow_one _⟩

variable [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]

/-- The multiplicative two-torsion subgroup in the actual relative torsion
functor. In its Hopf coordinates the inclusion is a surjection on rings,
and its geometric generic points are the identity and the given section. -/
def HasMuTwoClosure (F : Type) [Field F] [Algebra R F] (L : RelativeGroupLaw R f)
    (p : SchemeHomOver (affineBase R R) f) : Prop :=
  ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra R H),
    Module.Finite R H ∧ Module.Flat R H ∧ Coalgebra.IsCocomm R H ∧
    ∃ (C : TorsionCoordinates R L 2 H)
      (π : H →ₐc[R] MonoidAlgebra R (Multiplicative (ZMod 2))), Function.Surjective π ∧
      ∀ y : WithConv (H →ₐ[R] F),
        (∃ h : MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] F,
          h.comp (π : H →ₐ[R] MonoidAlgebra R (Multiplicative (ZMod 2))) = y.ofConv) ↔
        (C.points F y).val = L.one _ ∨ (C.points F y).val.1 = affineBase R F ≫ p.1

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem hasMuTwoClosure_of_reduction (K F : Type) [Field K] [CharZero K] [Algebra R K]
    [IsFractionRing R K] [Field F] [Algebra K F] [Algebra R F] [IsScalarTower R K F]
    [IsAlgClosed F] [Algebra.IsAlgebraic K F] (k : Type) [Field k] [Algebra R k]
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) (hc : L.IsCommutative)
    (hfin : IsFinite (L.schemeNsmul 2)) (hflat : AlgebraicGeometry.Flat (L.schemeNsmul 2))
    (p : L.torsionSubset (affineBase R R) 2) (hne : p.val ≠ L.one _)
    (hred : affineBase R k ≫ p.val.1 = (L.one (affineBase R k)).1) :
    HasMuTwoClosure F L p.val := by
  obtain ⟨H, hR, hH, fin, flat, comm, e, muls, nat⟩ :=
    L.exists_hopfAlgebra_torsion_of_isFinite_of_flat_schemeNsmul hc 2 hfin hflat
  let := fin
  let := flat
  let := comm
  let C : TorsionCoordinates R L 2 H := ⟨e, muls, nat⟩
  let q := (C.points R).symm p
  have hp : C.points R q = p := (C.points R).apply_symm_apply p
  have nontrivial : q ≠ 1 := by
    intro h
    exact hne ((congrArg Subtype.val hp).symm.trans ((congrArg (fun a ↦ (C.points R a).val) h).trans
      (C.one R)))
  have red : specialize (Algebra.ofId R k) q = 1 := by
    apply (C.points k).injective
    apply Subtype.ext
    apply Subtype.ext
    change (C.points k (specialize (Algebra.ofId R k) q)).val.1 = (C.points k 1).val.1
    rw [C.natural, hp, C.one]
    exact hred
  have divs (a : H) : (2 : R) ∣ q a - Coalgebra.counit (R := R) a := by
    apply Ideal.mem_span_singleton.mp
    rw [← hm]
    apply IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (algebraMap R k))
    change algebraMap R k (q a - Coalgebra.counit a) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun v : WithConv (H →ₐ[R] k) ↦ v a) red
  obtain ⟨π, surj, image⟩ := exists_mu_two_closure K F q nontrivial (C.square q) divs
  refine ⟨H, hR, hH, fin, flat, comm, C, π, surj, fun y ↦ ?_⟩
  let s := specialize (A := H) (Algebra.ofId R F)
  have hs : (s q)^2 = 1 := by rw [← map_pow, C.square, map_one]
  have gen : (C.points F (s q)).val.1 = affineBase R F ≫ p.val.1 := by
    change (C.points F (specialize (Algebra.ofId R F) q)).val.1 = _
    rw [C.natural, hp]
    rfl
  refine (image y).symm.trans ((powers_of_square hs y).trans ?_)
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl (C.one F)
    · exact Or.inr gen
  · rintro (h | h)
    · exact Or.inl ((C.points F).injective (Subtype.ext (h.trans (C.one F).symm)))
    · exact Or.inr ((C.points F).injective (Subtype.ext (Subtype.ext (h.trans gen.symm))))

end OggCES.DyadicClosure

