import OggCES.DyadicRelativeClosure
import OggCES.DyadicJacobianReduction

/-! # Descent of fixed two-torsion to a proper integral group scheme -/

noncomputable section
local prefix:max "↧" => CommRingCat.of
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian MonObj GrpObj
open scoped MonObj
open OggCES.AffineGroupReduction OggCES.DyadicClosure

namespace OggCES.DyadicClosure

variable {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec ↧R}

/-- The structure map of the affine base over itself is the identity. -/
theorem affineBase_self : affineBase R R = 𝟙 _ := Spec.map_id _

/-- Pullback of the integral identity gives the identity in every fibre. -/
theorem identity_pullback (L : RelativeGroupLaw R f) {T : Scheme.{0}} (t : T ⟶ Spec ↧R) :
    t ≫ (L.one (affineBase R R)).1 = (L.one t).1 :=
  congrArg Subtype.val (L.one_natural (affineBase R R) t t (by rw [affineBase_self, Category.comp_id]))

/-- Any additive point parametrization sends zero to the identity. -/
theorem identity_point (L : RelativeGroupLaw R f) {T : Scheme.{0}} (t : T ⟶ Spec ↧R)
    {B : Type} [AddGroup B] (e : B ≃ SchemeHomOver t f)
    (add : ∀ u v, e (u+v) = L.mul t (e u) (e v)) : e 0 = L.one t := by
  let := L.pointGroup t
  let φ : Multiplicative B →* SchemeHomOver t f :=
    MonoidHom.mk' (fun z : Multiplicative B ↦ e z.toAdd) (fun u v ↦ add u.toAdd v.toAdd)
  exact φ.map_one

/-- A nonzero, Galois-fixed geometric point killed by two extends to a
nonidentity integral section killed by two. -/
theorem rational_integral_two_section [IsDomain R] [ValuationRing R] [Algebra R ℚ]
    [IsFractionRing R ℚ] [IsProper f] (L : RelativeGroupLaw R f)
    (t : Spec ↧(AlgebraicClosure ℚ) ⟶ Spec ↧R)
    (gen : t = geometricGeneric (K := AlgebraicClosure ℚ) (R := R))
    {B : Type} [AddGroup B] (e : B ≃ SchemeHomOver t f)
    (add : ∀ u v, e (u+v) = L.mul t (e u) (e v))
    (z : B) (kill : 2 • z = 0) (nz : z ≠ 0)
    (fixed : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (e z).1 = (e z).1) :
    ∃ p : L.torsionSubset (affineBase R R) 2, t ≫ p.val.1 = (e z).1 ∧ p.val ≠ L.one _ := by
  subst t
  let t := geometricGeneric (K := AlgebraicClosure ℚ) (R := R)
  let G := ofRelative L
  let : IsProper G.X.hom := ‹IsProper f›
  let φ := relativePointsHom t L e add
  obtain ⟨x, hx, kx⟩ := integral_primary_of_fixed G (φ (Multiplicative.ofAdd z)) fixed 2
    (by rw [← map_pow, ← ofAdd_nsmul, kill, ofAdd_zero, map_one])
  let a := toIntegralBase (Over.mk (affineBase R R))
  let v := a ≫ x
  let p := overHomToSchemeHomOver v
  have hv : v ^ 2 = 1 := by
    change (a ≫ x) ^ 2 = 1
    rw [← MonObj.comp_pow, kx, MonObj.comp_one]
  have hp : p ∈ L.torsionSubset (affineBase R R) 2 :=
    (relative_point_pow L _ v 2).symm.trans ((congrArg overHomToSchemeHomOver hv).trans
      (L.overHomToSchemeHomOver_one _))
  have px : p.1 = x.left := by
    change affineBase R R ≫ x.left = x.left
    rw [affineBase_self, Category.id_comp]
  have generic : t ≫ p.1 = (e z).1 := by
    rw [px]
    exact congrArg Over.Hom.left hx
  refine ⟨⟨p, hp⟩, generic, fun h ↦ nz (e.injective (Subtype.ext ?_))⟩
  calc
    (e z).1 = t ≫ p.1 := generic.symm
    _ = t ≫ (L.one (affineBase R R)).1 := congrArg (fun v ↦ t ≫ v) (congrArg Subtype.val h)
    _ = (L.one t).1 := identity_pullback L t
    _ = (e 0).1 := congrArg Subtype.val (identity_point L t e add).symm

end OggCES.DyadicClosure


