import OggCES.GammaOneIntegralModelField
import OggCES.DyadicModularTwoFibre
import OggCES.SectionKummerRadicand


/-! # The mod-four square class of a line on the good integral model of X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction.DyadicModel

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.Limits TopologicalSpace
open ModularCurve OggCES.J1.Cuspidal OggCES.DyadicPicard
open scoped MonoidalCategory

set_option quotPrecheck false
variable (N : ℕ) [NeZero N]
local notation "R" => ↥(GaloisRep.ratLocalizedAt 2)
local prefix:max "↧" => CommRingCat.of
local notation "X" => integralCurve N 2
local notation "f" => integralCurveMap N 2
local notation "S" => IgusaScheme.modFourRing
local notation "q" => Ideal.Quotient.mk IgusaScheme.modFourIdeal
private abbrev fourMap := Spec.map (CommRingCat.ofHom q)
private abbrev twoMap := Spec.map (CommRingCat.ofHom IgusaScheme.modFourToPrime)

abbrev modFourCurve := pullback f fourMap
abbrev modFourBase := pullback.snd f fourMap
abbrev modFourProjection := pullback.fst f fourMap
abbrev primeMap := Spec.map (CommRingCat.ofHom (algebraMap R (ZMod 2)))
abbrev primeCurve := pullback f primeMap
abbrev primeProjection := pullback.fst f primeMap
abbrev primeBase := pullback.snd f primeMap

private theorem triangle : twoMap ≫ fourMap = primeMap := by
  rw [← Spec.map_comp]
  rfl

def primeToFour : primeCurve N ⟶ modFourCurve N :=
  pullback.lift (primeProjection N) (primeBase N ≫ twoMap)
    (by rw [Category.assoc,triangle]; exact pullback.condition)

theorem primeToFour_projection : primeToFour N ≫ modFourProjection N = primeProjection N :=
  pullback.lift_fst _ _ _

theorem primeToFour_cartesian :
    IsPullback (primeToFour N) (primeBase N) (modFourBase N) twoMap := by
  refine IsPullback.of_right (h₁₂ := modFourProjection N) ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback f fourMap)
  rw [primeToFour_projection,triangle]
  exact IsPullback.of_hasPullback _ _

set_option backward.isDefEq.respectTransparency.types false in
instance : IsClosedImmersion (modFourProjection N) := by
  change IsClosedImmersion (pullback.fst (integralCurveMap N 2)
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk IgusaScheme.modFourIdeal))))
  exact MorphismProperty.pullback_fst _ _ (IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mk IgusaScheme.modFourIdeal)) Ideal.Quotient.mk_surjective)

def scalar : R →+* Γ(modFourCurve N,⊤) :=
  (((Scheme.ΓSpecIso ↧S).inv ≫ (modFourBase N).appTop).hom).comp q

/-- All global units on the mod-four fibre of the actual good model of X₁(N)
lift to units of the dyadic local integers. -/
theorem scalar_units_surjective (good : ¬ 2 ∣ N) :
    Function.Surjective (Units.map (scalar N).toMonoidHom) := by
  obtain ⟨proper,smooth,integral⟩ := integralCurve_good N 2 good
  exact IgusaScheme.modFour_global_unit_lifts_of_model f

/-- Every affine chart in the mod-four fibre surjects on its mod-two
functions and units, and the kernel on functions is (2). -/
theorem affine_reduction {U : (modFourCurve N).Opens} (affine : IsAffineOpen U) :
    let φ := ((primeToFour N).app U).hom
    Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {(2:Γ(modFourCurve N,U))} ∧
      Function.Surjective (Units.map φ.toMonoidHom) ∧ ∀ a b : Γ(modFourCurve N,U), φ a = φ b → a^2 = b^2 :=
  affine_sections_of_mod_two_pullback IgusaScheme.four_eq_zero_modFourRing IgusaScheme.modFourToPrime
    IgusaScheme.modFourToPrime_surjective IgusaScheme.modFourToPrime_ker _ _ _ (primeToFour_cartesian N) affine

local instance : IsIntegral X := integralCurve_integral N 2

set_option backward.isDefEq.respectTransparency.types false in
/-- If an invertible line on the integral model has trivial square and
trivial special fibre, a single scalar describes its square coefficients
on every chart modulo four. The coefficients come from an actual section
radicand on the integral model. -/
theorem square_coefficients_mod_four (good : ¬ 2 ∣ N) (L : (X).Modules)
    (line : Scheme.Modules.IsInvertible L) (pairing : Nonempty (L ⊗ L ≅ 𝟙_ _))
    (special : Nonempty ((Scheme.Modules.pullback (primeProjection N)).obj L ≅ 𝟙_ _)) :
    ∃ (d : SectionRadicand L) (c : Rˣ), ∀ i, ∃ b : (Γ(modFourCurve N,modFourProjection N ⁻¹ᵁ d.cover.U i))ˣ,
      pullUnits (modFourProjection N) (d.cover.U i) (d.coefficient i) =
        resUnits le_top (Units.map (scalar N).toMonoidHom c) * b^2 := by
  obtain ⟨proper,_,_⟩ := integralCurve_good N 2 good
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨d⟩ := exists_sectionRadicand L line pairing
  let P := modFourProjection N
  let G := primeToFour N
  let δ := (Scheme.Modules.pullbackCongr (primeToFour_projection N)).app L ≪≫ special.some
  have four (U : (modFourCurve N).Opens) : (4:Γ(modFourCurve N,U)) = 0 := by
    let b := ((Scheme.ΓSpecIso ↧S).inv ≫ (modFourBase N).appLE ⊤ U le_top).hom
    simpa only [map_ofNat,map_zero] using congrArg b IgusaScheme.four_eq_zero_modFourRing
  have onto (i : d.cover.ι) := (affine_reduction N ((d.cover.isAffineOpen i).preimage P)).2.2.1
  have ker (v : d.cover.Idx 1) := (affine_reduction N
    ((Scheme.OrderedAffineCover.isAffineOpen_inter f d.cover v).preimage P)).2.1.le
  obtain ⟨a,ha⟩ := d.modFour_unit P G δ four onto ker
  obtain ⟨c,rfl⟩ := scalar_units_surjective N good a
  exact ⟨d,c,ha⟩

end OggCES.J1.GoodReduction.DyadicModel
