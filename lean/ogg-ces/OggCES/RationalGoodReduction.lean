module

public import OggCES.RationalLocalPadicComparison

/-! Rational primary torsion on a proper group over the p-local integers is
detected by reduction, also when p equals the torsion prime. -/

@[expose] public section
noncomputable section

local prefix:max "↧" => CommRingCat.of

namespace OggCES.AffineGroupReduction
open CategoryTheory AlgebraicGeometry
open scoped MonObj

variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Algebra R ℚ]
  [IsFractionRing R ℚ] [Field K] [Algebra ℚ K] [IsGalois ℚ K]

abbrev geometricGeneric : Spec ↧K ⟶ Spec ↧R :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R ℚ))

omit [IsGalois ℚ K] in
/-- Pullback to the geometric generic point distinguishes integral sections. -/
theorem geometricGeneric_injective (G : Grp (Over (Spec ↧R))) [IsProper G.X.hom] :
    Function.Injective (fun x : Over.mk (𝟙 (Spec ↧R)) ⟶ G.X =>
      toIntegralBase (Over.mk (geometricGeneric (K := K) (R := R))) ≫ x) := by
  intro x y e
  apply Over.OverMorphism.ext
  apply OggCES.J0.proper_valuation_extension_ext (k := ℚ) (K := K) G.X.hom (𝟙 _) _ _ x.w y.w
  exact (Category.assoc ..).symm.trans ((congrArg Over.Hom.left e).trans (Category.assoc ..))

/-- A Galois-fixed primary geometric point has a primary integral representative. -/
theorem integral_primary_of_fixed (G : Grp (Over (Spec ↧R))) [IsProper G.X.hom]
    (z : Over.mk (geometricGeneric (K := K) (R := R)) ⟶ G.X)
    (fixed : ∀ σ : K ≃ₐ[ℚ] K, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z.left = z.left)
    (n : ℕ) (hz : z^n = 1) :
    ∃ x : Over.mk (𝟙 (Spec ↧R)) ⟶ G.X,
      toIntegralBase (Over.mk (geometricGeneric (K := K) (R := R))) ≫ x = z ∧ x^n = 1 := by
  obtain ⟨w,⟨hw,hz'⟩,_⟩ := OggCES.J0.proper_integral_point_of_galois_fixed (k := ℚ)
    G.X.hom (𝟙 _) z.left (by rw [Category.comp_id]; exact z.w) fixed
  let x : Over.mk (𝟙 (Spec ↧R)) ⟶ G.X := Over.homMk w hw
  let a := toIntegralBase (Over.mk (geometricGeneric (K := K) (R := R)))
  have q : a ≫ x = z := Over.OverMorphism.ext ((Category.assoc ..).trans hz')
  refine ⟨x,q,?_⟩
  apply geometricGeneric_injective (K := K) G
  change a ≫ x^n = a ≫ 1
  rw [MonObj.comp_pow, q, hz, MonObj.comp_one]

/-- Geometric reduction on a proper group over ℤ_(p) is injective on Galois-fixed
ℓ-primary torsion. Its only specialization condition is the valuative compatibility
on the integral representatives of these two points. -/
theorem geometric_primary_eq_of_equal_reductions (p : ℕ) [Fact p.Prime]
    [(Ideal.span {(p : ℤ)}).IsPrime] [IsLocalization.AtPrime R (Ideal.span {(p : ℤ)})]
    (G : Grp (Over (Spec ↧R))) [IsProper G.X.hom] [IsCommMonObj G.X]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (odd : 2 < ℓ) [IsFinite (powerMap G ℓ).hom.hom.left]
    {k : Type} [Field k] [CharP k p] (i : R →+* k)
    (z w : Over.mk (geometricGeneric (K := K) (R := R)) ⟶ G.X)
    (fz : ∀ σ : K ≃ₐ[ℚ] K, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z.left = z.left)
    (fw : ∀ σ : K ≃ₐ[ℚ] K, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ w.left = w.left)
    (hz : ∃ a : ℕ, z ^ (ℓ^a) = 1) (hw : ∃ b : ℕ, w ^ (ℓ^b) = 1)
    (red : ∀ x y : Over.mk (𝟙 (Spec ↧R)) ⟶ G.X,
      toIntegralBase (Over.mk (geometricGeneric (K := K) (R := R))) ≫ x = z →
      toIntegralBase (Over.mk (geometricGeneric (K := K) (R := R))) ≫ y = w →
      Spec.map (CommRingCat.ofHom i) ≫ x.left = Spec.map (CommRingCat.ofHom i) ≫ y.left) : z = w := by
  obtain ⟨a,ha⟩ := hz
  obtain ⟨b,hb⟩ := hw
  obtain ⟨x,hx,px⟩ := integral_primary_of_fixed G z fz _ ha
  obtain ⟨y,hy,py⟩ := integral_primary_of_fixed G w fw _ hb
  have eqn := rationalLocal_primary_ext p R G ℓ hℓ odd i x y ⟨a,px⟩ ⟨b,py⟩ (red x y hx hy)
  exact hx.symm.trans ((congrArg (_ ≫ ·) eqn).trans hy)

end OggCES.AffineGroupReduction
