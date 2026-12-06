
/-
SPDX-License-Identifier: Apache-2.0

Compatibility with the relative group law of the FLT dependency
at 6e837e75355538c7f80bab5b956861e86c4eacc2.
-/
import Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
import Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
import OggCES.RationalGoodReduction

noncomputable section
local prefix:max "↧" => CommRingCat.of
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian MonObj GrpObj
open scoped MonObj

namespace OggCES.AffineGroupReduction
variable {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec ↧R}

/-- The group in the slice category determined by the relative pointwise group law. -/
def ofRelative (L : RelativeGroupLaw R f) : Grp (Over (Spec ↧R)) :=
  letI := L.grpObjOverMk
  ⟨Over.mk f⟩

theorem ofRelative_comm (L : RelativeGroupLaw R f) (hc : L.IsCommutative) :
    IsCommMonObj (ofRelative L).X := by
  exact L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr hc

theorem relative_point_pow (L : RelativeGroupLaw R f) {T : Scheme.{0}} (t : T ⟶ Spec ↧R)
    (x : Over.mk t ⟶ (ofRelative L).X) (n : ℕ) :
    overHomToSchemeHomOver (x ^ n) = L.nsmul t n (overHomToSchemeHomOver x) := by
  induction n with
  | zero =>
    rw [pow_zero, L.nsmul_zero]
    exact L.overHomToSchemeHomOver_one t
  | succ n ih =>
    rw [pow_succ, L.nsmul_succ]
    exact (L.overHomToSchemeHomOver_mul t (x ^ n) x).trans (congrArg (fun a => L.mul t a _) ih)

/-- The categorical power morphism is the actual multiplication-by-n morphism. -/
theorem relative_powerMap (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (n : ℕ) :
    let := ofRelative_comm L hc
    (powerMap (ofRelative L) n).hom.hom.left = L.schemeNsmul n := by
  let := ofRelative_comm L hc
  exact congrArg Subtype.val (relative_point_pow L f (𝟙 (Over.mk f)) n)

def relativePointsHom {T : Scheme.{0}} (t : T ⟶ Spec ↧R) (L : RelativeGroupLaw R f)
    {J : Type} [AddGroup J] (e : J ≃ SchemeHomOver t f)
    (add : ∀ x y, e (x + y) = L.mul t (e x) (e y)) :
    Multiplicative J →* (Over.mk t ⟶ (ofRelative L).X) :=
  MonoidHom.mk' (fun z : Multiplicative J => schemeHomOverToOverHom (e z.toAdd)) (by
    intro x y
    apply overHomToSchemeHomOver_injective
    exact (add x.toAdd y.toAdd).trans
      (L.overHomToSchemeHomOver_mul t (schemeHomOverToOverHom (e x.toAdd))
        (schemeHomOverToOverHom (e y.toAdd))).symm)

theorem relativePointsHom_injective {T : Scheme.{0}} (t : T ⟶ Spec ↧R) (L : RelativeGroupLaw R f)
    {J : Type} [AddGroup J] (e : J ≃ SchemeHomOver t f)
    (add : ∀ x y, e (x + y) = L.mul t (e x) (e y)) :
    Function.Injective (relativePointsHom t L e add) := by
  intro x y eqn
  exact Multiplicative.toAdd.injective (e.injective (Subtype.ext (congrArg Over.Hom.left eqn)))

/-- A pointwise model given by the relative Jacobian functor detects rational
primary torsion when its integral specializations agree. -/
theorem eq_of_relative_reduction (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsPrime]
    [IsLocalization.AtPrime R (Ideal.span {(p : ℤ)})] [IsDomain R] [ValuationRing R]
    [Algebra R ℚ] [IsFractionRing R ℚ] {K : Type} [Field K] [Algebra ℚ K] [IsGalois ℚ K]
    {k : Type} [Field k] [CharP k p] (i : R →+* k) (t : Spec ↧K ⟶ Spec ↧R)
    (gen : t = geometricGeneric (K := K) (R := R)) (L : RelativeGroupLaw R f)
    (hc : L.IsCommutative) [IsProper f] (ℓ : ℕ) (hℓ : ℓ.Prime) (odd : 2 < ℓ)
    (finite : IsFinite (L.schemeNsmul ℓ)) {J : Type} [AddGroup J] (e : J ≃ SchemeHomOver t f)
    (add : ∀ x y, e (x + y) = L.mul t (e x) (e y)) (z w : J)
    (fixed : ∀ x ∈ ({z,w} : Set J), ∀ σ : K ≃ₐ[ℚ] K,
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (e x).1 = (e x).1)
    (hz : ∃ a : ℕ, (ℓ^a) • z = 0) (hw : ∃ b : ℕ, (ℓ^b) • w = 0)
    (red : ∀ x y : Spec ↧R ⟶ X, x ≫ f = 𝟙 _ → y ≫ f = 𝟙 _ →
      t ≫ x = (e z).1 → t ≫ y = (e w).1 →
      Spec.map (CommRingCat.ofHom i) ≫ x = Spec.map (CommRingCat.ofHom i) ≫ y) : z = w := by
  subst t
  let G := ofRelative L
  let : IsProper G.X.hom := ‹IsProper f›
  let : IsCommMonObj G.X := ofRelative_comm L hc
  let : IsFinite (powerMap G ℓ).hom.hom.left := relative_powerMap L hc ℓ ▸ finite
  let φ := relativePointsHom (geometricGeneric (K := K) (R := R)) L e add
  have kill (v : J) {n : ℕ} (h : n • v = 0) : (φ (Multiplicative.ofAdd v)) ^ n = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, h, ofAdd_zero, map_one]
  apply Multiplicative.ofAdd.injective
  apply relativePointsHom_injective _ L e add
  apply geometric_primary_eq_of_equal_reductions p G ℓ hℓ odd i
  · exact fixed z (by simp)
  · exact fixed w (by simp)
  · obtain ⟨a,ha⟩ := hz
    exact ⟨a,kill z ha⟩
  · obtain ⟨b,hb⟩ := hw
    exact ⟨b,kill w hb⟩
  · intro x y hx hy
    exact red x.left y.left x.w y.w (congrArg Over.Hom.left hx) (congrArg Over.Hom.left hy)

end OggCES.AffineGroupReduction
