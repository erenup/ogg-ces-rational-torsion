import OggCES.NormalizedInfinityChart
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Finiteness of the normalization over both charts of the j-line. -/

section
noncomputable section

namespace OggCES.J0.NormalizedCharts

open Polynomial GlobalTate IntermediateField
open scoped Polynomial IntermediateField RatFunc IntermediateField.algebraAdjoinAdjoin
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Normalization of an affine line in a finite separable extension of its
function field is finite. -/
theorem chart_finite (a : F) (ha : Transcendental k a) [FiniteDimensional k⟮a⟯ F]
    [Algebra.IsSeparable k⟮a⟯ F] : Module.Finite (line k a) (normalizedLine k a) := by
  let e := Polynomial.algEquivOfTranscendental k a ha
  let : IsNoetherianRing (line k a) := isNoetherianRing_of_ringEquiv k[X] e.toRingEquiv
  let : IsIntegrallyClosed (line k a) := IsIntegrallyClosed.of_equiv e.toRingEquiv
  let : Algebra (line k a) k⟮a⟯ := by unfold line; infer_instance
  let : IsFractionRing (line k a) k⟮a⟯ := by unfold line; infer_instance
  let : IsScalarTower (line k a) k⟮a⟯ F := IsScalarTower.of_algebraMap_eq' rfl
  let := IsIntegralClosure.isNoetherian (line k a) k⟮a⟯ F (normalizedLine k a)
  infer_instance

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.finiteField

variable (L : Type*) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0)

local instance constantTower : IsScalarTower L (RatFunc L) (field L N hN) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap L (field L N hN) c = rationalBase L N hN (algebraMap L (RatFunc L) c)
    have e := (polynomialBase_C L N hN c).symm
    change _ = rationalBase L N hN (algebraMap L[X] (RatFunc L) (C c)) at e
    simpa only [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using e

local instance (a : field L N hN) : CommRing (line L a) := (line L a).toCommRing
local instance (a : field L N hN) : CommRing (normalizedLine L a) := (normalizedLine L a).toCommRing
local instance (a : field L N hN) : Algebra (line L a) (normalizedLine L a) := (normalizedLine L a).algebra

local instance chartModule (a : field L N hN) : Module (line L a) (normalizedLine L a) :=
  (normalizedLine L a).algebra.toModule

/-- Both basic normalization charts are finite over their respective affine
coordinates. This statement includes every transcendental coordinate of the
same one-variable Fourier field. -/
theorem level_chart_finite (a : field L N hN) (ha : Transcendental L a) :
    Module.Finite (line L a) (normalizedLine L a) := by
  let lowAlg : Algebra L L⟮a⟯ := (L⟮a⟯).toSubalgebra.algebra
  let _ : SMul L L⟮a⟯ := lowAlg.toSMul
  let _ : Module L L⟮a⟯ := @Algebra.toModule L L⟮a⟯ _ _ lowAlg
  let : FiniteDimensional L⟮a⟯ (field L N hN) := FunctionField.finiteDimensional_of_adjoin_transcendental ha
  let : CharZero (field L N hN) := charZero_of_injective_ringHom (f := algebraMap L _) (algebraMap L _).injective
  let : CharZero L⟮a⟯ := charZero_of_injective_ringHom (f := algebraMap L L⟮a⟯) (algebraMap L L⟮a⟯).injective
  let : Algebra.IsAlgebraic L⟮a⟯ (field L N hN) := Algebra.IsAlgebraic.of_finite _ _
  let : Algebra.IsSeparable L⟮a⟯ (field L N hN) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact chart_finite a ha

/-- The chart projection to the corresponding copy of the affine line. -/
def chartProjection (a : field L N hN) :
    Spec (.of (normalizedLine L a)) ⟶ Spec (.of (line L a)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (line L a) (normalizedLine L a)))

theorem chartProjection_finite (a : field L N hN) (ha : Transcendental L a) :
    IsFinite (chartProjection L N hN a) := by
  apply (IsFinite.SpecMap_iff _).mpr
  change (algebraMap (line L a) (normalizedLine L a)).Finite
  apply (RingHom.finite_algebraMap (A := line L a) (B := normalizedLine L a)).mpr
  exact level_chart_finite L N hN a ha

theorem jProjection_finite : IsFinite (chartProjection L N hN (parameter L N hN)) :=
  chartProjection_finite L N hN _ (parameter_transcendental L N hN)

theorem inverseProjection_finite : IsFinite (chartProjection L N hN (parameter L N hN)⁻¹) :=
  chartProjection_finite L N hN _ fun h ↦ parameter_transcendental L N hN (IsAlgebraic.inv_iff.mp h)

section Gluing

variable (k : Type*) [CommRing k] {F : Type*} [Field F] [Algebra k F]

def lineOpen (a : F) (_ : a ≠ 0) : Spec (.of (torus k a)) ⟶ Spec (.of (line k a)) :=
  letI := lineToTorus k a
  Spec.map (CommRingCat.ofHom (algebraMap (line k a) (torus k a)))

instance (a : F) (ha : a ≠ 0) : IsOpenImmersion (lineOpen k a ha) := by
  let := lineToTorus k a
  let := torus_away k a ha
  exact IsOpenImmersion.of_isLocalization (coordinate k a)

def baseTorusEquiv (a : F) : torus k a⁻¹ ≃+* torus k a :=
  (Subalgebra.equivOfEq _ _ (torus_inv k a)).toRingEquiv

def inverseLineOpen (a : F) (ha : a ≠ 0) : Spec (.of (torus k a)) ⟶ Spec (.of (line k a⁻¹)) :=
  (Scheme.Spec.mapIso (baseTorusEquiv k a).toCommRingCatIso.op).hom ≫ lineOpen k a⁻¹ (inv_ne_zero ha)

instance (a : F) (ha : a ≠ 0) : IsOpenImmersion (inverseLineOpen k a ha) := by
  unfold inverseLineOpen
  infer_instance

/-- The two affine lines glued on the locus where the reciprocal parameter
is defined. -/
def baseLine (a : F) (ha : a ≠ 0) : Scheme :=
  pushout (lineOpen k a ha) (inverseLineOpen k a ha)

def mapLine (a : F) : Spec (.of (normalizedLine k a)) ⟶ Spec (.of (line k a)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (line k a) (normalizedLine k a)))

def mapTorus (a : F) : Spec (.of (normalizedTorus k a)) ⟶ Spec (.of (torus k a)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (torus k a) (normalizedTorus k a)))

private theorem open_natural (a : F) (ha : a ≠ 0) :
    overlapOpen k a ha ≫ mapLine k a = mapTorus k a ≫ lineOpen k a ha := by
  unfold overlapOpen mapLine mapTorus lineOpen
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

private theorem inverse_open_natural (a : F) (ha : a ≠ 0) :
    reciprocalOpen k a ha ≫ mapLine k a⁻¹ = mapTorus k a ≫ inverseLineOpen k a ha := by
  rw [reciprocalOpen, inverseLineOpen, Category.assoc, open_natural, ← Category.assoc, ← Category.assoc]
  congr 1
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  rfl

/-- The global j morphism constructed by gluing the two normalization maps. -/
def projection (a : F) (ha : a ≠ 0) : glued k a ha ⟶ baseLine k a ha := by
  unfold glued baseLine
  exact pushout.desc (mapLine k a ≫ pushout.inl (lineOpen k a ha) (inverseLineOpen k a ha))
    (mapLine k a⁻¹ ≫ pushout.inr (lineOpen k a ha) (inverseLineOpen k a ha)) (by
      simp only [reassoc_of% open_natural, reassoc_of% inverse_open_natural, pushout.condition])

theorem projection_first (a : F) (ha : a ≠ 0) :
    firstOpen k a ha ≫ projection k a ha = mapLine k a ≫ pushout.inl _ _ := pushout.inl_desc _ _ _

theorem projection_second (a : F) (ha : a ≠ 0) :
    secondOpen k a ha ≫ projection k a ha = mapLine k a⁻¹ ≫ pushout.inr _ _ := pushout.inr_desc _ _ _

end Gluing

end OggCES.J0.NormalizedCharts
