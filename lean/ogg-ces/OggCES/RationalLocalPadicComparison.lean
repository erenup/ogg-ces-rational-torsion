module

public import OggCES.PrimaryReductionBaseChange
public import OggCES.ProperGaloisPointDescent
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Comparison between integral sections over the localization of the integers at
a prime and the sections over the p-adic integers and the geometric residue field. -/

@[expose] public section
noncomputable section

local prefix:max "↧" => CommRingCat.of

namespace OggCES.AffineGroupReduction
open CategoryTheory AlgebraicGeometry
open scoped MonObj

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [(Ideal.span {(p : ℤ)}).IsPrime]
  [IsLocalization.AtPrime R (Ideal.span {(p : ℤ)})]

/-- The embedding of the p-local integers into their completion, constructed on
any ring exhibiting that localization. -/
def localToPadic : R →+* ℤ_[p] :=
  IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (S := R)
    (g := Int.castRingHom ℤ_[p]) (fun a => by
      apply IsLocalRing.notMem_maximalIdeal.mp
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
      simp only [Int.coe_castRingHom, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun h => a.2 (Ideal.mem_span_singleton.mpr h))

/-- Any two maps out of the p-local integers to a given coefficient ring are equal. -/
theorem rationalLocal_ringHom_ext (p : ℕ) (R : Type) [CommRing R]
    [(Ideal.span {(p : ℤ)}).IsPrime] [IsLocalization.AtPrime R (Ideal.span {(p : ℤ)})]
    {A : Type*} [CommRing A] (f g : R →+* A) : f = g :=
  IsLocalization.ringHom_ext (Ideal.span {(p : ℤ)}).primeCompl (Subsingleton.elim _ _)

/-- The actual local-to-p-adic morphism is compatible with any geometric residue map. -/
theorem localToPadic_residue {k : Type} [Field k] [CharP k p] (i : R →+* k) :
    ((ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod).comp (localToPadic p R) = i :=
  rationalLocal_ringHom_ext p R _ _

/-- Its generic fiber agrees with the canonical rational point of the completion. -/
theorem localToPadic_generic [Algebra R ℚ] :
    (algebraMap ℤ_[p] ℚ_[p]).comp (localToPadic p R) =
      (algebraMap ℚ ℚ_[p]).comp (algebraMap R ℚ) := rationalLocal_ringHom_ext p R _ _

/-- Pull an integral section back along the structure map of a test scheme. -/
def toIntegralBase {S : Scheme} (A : Over S) : A ⟶ Over.mk (𝟙 S) :=
  Over.homMk A.hom (Category.comp_id _)

local instance : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra

/-- On a proper group over the p-local integers with finite [ℓ], any two integral
ℓ-primary sections equal after a geometric residue extension are already equal. -/
theorem rationalLocal_primary_ext [IsDomain R] [ValuationRing R] [Algebra R ℚ]
    [IsFractionRing R ℚ] (G : Grp (Over (Spec ↧R))) [IsProper G.X.hom]
    [IsCommMonObj G.X] (ℓ : ℕ) (hℓ : ℓ.Prime) (odd : 2 < ℓ)
    [IsFinite (powerMap G ℓ).hom.hom.left] {k : Type} [Field k] [CharP k p] (i : R →+* k)
    (x y : Over.mk (𝟙 (Spec ↧R)) ⟶ G.X)
    (hx : ∃ a : ℕ, x ^ (ℓ^a) = 1) (hy : ∃ b : ℕ, y ^ (ℓ^b) = 1)
    (red : Spec.map (CommRingCat.ofHom i) ≫ x.left = Spec.map (CommRingCat.ofHom i) ≫ y.left) :
    x = y := by
  let s := Spec.map (CommRingCat.ofHom (localToPadic p R))
  let a := toIntegralBase ((Over.map s).obj ((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])))
  have prim (z : Over.mk (𝟙 (Spec ↧R)) ⟶ G.X) {b : ℕ} (h : z ^ (ℓ^b) = 1) :
      ((Over.map s).map (baseChangeArrow (D := ℚ_[p])) ≫ a ≫ z) ^ (ℓ^b) = 1 := by
    rw [← Category.assoc, ← MonObj.comp_pow, h, MonObj.comp_one]
  have residue : Spec.map (CommRingCat.ofHom PadicInt.toZMod) ≫ s ≫ x.left =
      Spec.map (CommRingCat.ofHom PadicInt.toZMod) ≫ s ≫ y.left := by
    apply OggCES.J0.baseChange_fieldPoint_injective (ZMod.castHom (dvd_refl p) k) G.X.left
    dsimp only [s]
    simp only [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    rw [rationalLocal_ringHom_ext p R ((ZMod.castHom (dvd_refl p) k).comp
      (PadicInt.toZMod.comp (localToPadic p R))) i]
    exact red
  have he : a ≫ x = a ≫ y := by
    apply baseChange_integral_primary_injective p s G ℓ hℓ odd
    · obtain ⟨b,hb⟩ := hx
      exact ⟨b, prim x hb⟩
    · obtain ⟨b,hb⟩ := hy
      exact ⟨b, prim y hb⟩
    · apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom PadicInt.toZMod) ≫
          ((((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])).hom ≫ s) ≫ x.left) =
        Spec.map (CommRingCat.ofHom PadicInt.toZMod) ≫
          ((((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])).hom ≫ s) ≫ y.left)
      have idEq : ((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])).hom = 𝟙 _ := Spec.map_id _
      have e' : ((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])).hom ≫ s = s :=
        (congrArg (· ≫ s) idEq).trans (Category.id_comp s)
      exact (congrArg (fun t : Spec ↧ℤ_[p] ⟶ Spec ↧R =>
        Spec.map (CommRingCat.ofHom PadicInt.toZMod) ≫ t ≫ x.left) e').trans
        (residue.trans (congrArg (fun t : Spec ↧ℤ_[p] ⟶ Spec ↧R =>
        Spec.map (CommRingCat.ofHom PadicInt.toZMod) ≫ t ≫ y.left) e').symm)
  have e : s ≫ x.left = s ≫ y.left := by
    have e := congrArg (fun z => Over.Hom.left z) he
    change (((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])).hom ≫ s) ≫ x.left =
      (((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])).hom ≫ s) ≫ y.left at e
    have idEq : ((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])).hom = 𝟙 _ := Spec.map_id _
    have e' : ((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])).hom ≫ s = s :=
      (congrArg (· ≫ s) idEq).trans (Category.id_comp s)
    rw [e'] at e
    exact e
  apply Over.OverMorphism.ext
  apply OggCES.J0.proper_valuation_extension_ext (k := ℚ) (K := ℚ_[p]) G.X.hom (𝟙 _) _ _ x.w y.w
  have eqg := congrArg (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])) ≫ ·) e
  dsimp only [s] at eqg
  simpa only [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, localToPadic_generic p R] using eqg

end OggCES.AffineGroupReduction
