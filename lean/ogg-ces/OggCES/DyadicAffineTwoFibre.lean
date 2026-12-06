import OggCES.DyadicFibreSquares
import Theorems.Thm_AlgebraicGeometry_IsPullback_surjective_app_and_ker_app_eq_map_ker_of_isAffineOpen

/-! # Reduction of affine sections from the mod-four curve to its mod-two fibre -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace OggCES.DyadicPicard
local prefix:max "↧" => CommRingCat.of

/-- An affine chart on a cartesian mod-two fibre over a mod-four scheme
has surjective reduction, including on units. The kernel is (2), and two
local sections with equal reductions have equal squares. -/
theorem affine_sections_of_mod_two_pullback {R S : Type} [CommRing R] [CommRing S]
    (four : (4:R) = 0) (π : R →+* S) (onto : Function.Surjective π)
    (baseKer : RingHom.ker π = Ideal.span {(2:R)})
    {X Z : Scheme.{0}} (f : X ⟶ Spec ↧R) (z : Z ⟶ Spec ↧S)
    (i : Z ⟶ X) (cart : IsPullback i z f (Spec.map (CommRingCat.ofHom π)))
    {U : X.Opens} (affine : IsAffineOpen U) :
    let φ := (i.app U).hom
    Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {(2:Γ(X,U))} ∧
      Function.Surjective (Units.map φ.toMonoidHom) ∧ ∀ a b : Γ(X,U), φ a = φ b → a^2 = b^2 := by
  intro φ
  have nil : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [baseKer, Ideal.span_singleton_pow, show (2:R)^2 = 4 by ring, four, Ideal.span_singleton_zero]
    rfl
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom f U
  obtain ⟨surj,ker⟩ := AlgebraicGeometry.IsPullback.surjective_app_and_ker_app_eq_map_ker_of_isAffineOpen
    π onto nil f z i cart U affine
  have kerφ : RingHom.ker φ = Ideal.span {(2:Γ(X,U))} := by
    rw [ker, baseKer, Ideal.map_span, Set.image_singleton, map_ofNat]
  have four' : (4:Γ(X,U)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap R Γ(X,U)) four
  refine ⟨surj,kerφ,?_,fun _ _ ↦ equal_squares_of_equal_mod_two φ four' kerφ.le⟩
  intro u
  obtain ⟨a,ha⟩ := surj u.val
  have hau : IsUnit (φ a) := ha ▸ u.isUnit
  let au := (isUnit_of_unit_mod_two φ surj four' kerφ.le a hau).unit
  exact ⟨au, Units.ext (by change φ au.val = u.val; simpa only [au, IsUnit.unit_spec] using ha)⟩

/-- The canonical base change modulo two is an instance of this comparison. -/
theorem affine_sections_mod_four_to_two {R : Type} [CommRing R] (four : (4:R) = 0)
    {X : Scheme.{0}} (f : X ⟶ Spec ↧R) {U : X.Opens} (affine : IsAffineOpen U) :
    let I := Ideal.span {(2:R)}
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let φ := ((pullback.fst f q).app U).hom
    Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {(2:Γ(X,U))} ∧
      Function.Surjective (Units.map φ.toMonoidHom) ∧ ∀ a b : Γ(X,U), φ a = φ b → a^2 = b^2 := by
  intro I q φ
  exact affine_sections_of_mod_two_pullback four (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    Ideal.mk_ker f (pullback.snd f q) (pullback.fst f q) (.of_hasPullback _ _) affine

end OggCES.DyadicPicard
