import OggCES.NormalizedLineLocalization
import OggCES.NormalizedScalarChange
import Mathlib.RingTheory.Localization.Integral
import Mathlib.AlgebraicGeometry.Limits

/-! The integral closures of the two reciprocal affine charts of the j-line
and their common principal open in the Fourier function field. -/

section
noncomputable section

namespace OggCES.J0.NormalizedCharts

open scoped Polynomial
open Polynomial

variable (k : Type*) [CommRing k] {F : Type*} [Field F] [Algebra k F]

attribute [local instance] lineToTorus torusTower normalizedAlgebra

/-- Interchanging the two reciprocal parameters preserves the normalization
of their common torus inside the same function field. -/
def reciprocalTorusEquiv (a : F) : normalizedTorus k a⁻¹ ≃+* normalizedTorus k a :=
  RingEquiv.subringCongr (show (normalizedTorus k a⁻¹).toSubring = (normalizedTorus k a).toSubring by
    unfold normalizedTorus
    rw [torus_inv])

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

def overlapOpen (a : F) (_ : a ≠ 0) :
    Spec (.of (normalizedTorus k a)) ⟶ Spec (.of (normalizedLine k a)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (normalizedLine k a) (normalizedTorus k a)))

instance (a : F) (ha : a ≠ 0) : IsOpenImmersion (overlapOpen k a ha) := by
  let := normalized_away k a ha
  exact IsOpenImmersion.of_isLocalization (normalizedCoordinate k a)

def reciprocalOpen (a : F) (ha : a ≠ 0) :
    Spec (.of (normalizedTorus k a)) ⟶ Spec (.of (normalizedLine k a⁻¹)) :=
  (Scheme.Spec.mapIso (reciprocalTorusEquiv k a).toCommRingCatIso.op).hom ≫
    overlapOpen k a⁻¹ (inv_ne_zero ha)

instance (a : F) (ha : a ≠ 0) : IsOpenImmersion (reciprocalOpen k a ha) := by
  unfold reciprocalOpen
  infer_instance

/-- The scheme obtained by gluing the two affine integral closures over their
common principal open, with reciprocal parameters on the two charts. -/
def glued (a : F) (ha : a ≠ 0) : Scheme := pushout (overlapOpen k a ha) (reciprocalOpen k a ha)

def gluedCover (a : F) (ha : a ≠ 0) : (glued k a ha).OpenCover :=
  Scheme.IsLocallyDirected.openCover (span (overlapOpen k a ha) (reciprocalOpen k a ha))

def firstOpen (a : F) (ha : a ≠ 0) : Spec (.of (normalizedLine k a)) ⟶ glued k a ha :=
  pushout.inl (overlapOpen k a ha) (reciprocalOpen k a ha)

def secondOpen (a : F) (ha : a ≠ 0) : Spec (.of (normalizedLine k a⁻¹)) ⟶ glued k a ha :=
  pushout.inr (overlapOpen k a ha) (reciprocalOpen k a ha)

instance (a : F) (ha : a ≠ 0) : IsOpenImmersion (firstOpen k a ha) := by
  change IsOpenImmersion (colimit.ι (span (overlapOpen k a ha) (reciprocalOpen k a ha)) _)
  infer_instance

instance (a : F) (ha : a ≠ 0) : IsOpenImmersion (secondOpen k a ha) := by
  change IsOpenImmersion (colimit.ι (span (overlapOpen k a ha) (reciprocalOpen k a ha)) _)
  infer_instance

section Level

open GlobalTate
attribute [local instance] GlobalTate.polyAlg

variable (L : Type*) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0)

abbrev parameter := polynomialBase L N hN X

theorem parameter_transcendental : Transcendental L (parameter L N hN) := by
  intro h
  have alg := h.algHom (field L N hN).val
  change IsAlgebraic L (polynomialBase L N hN X).val at alg
  rw [polynomialBase_X] at alg
  exact j_transcendental L alg

theorem parameter_ne_zero : parameter L N hN ≠ 0 := by
  intro zero
  apply parameter_transcendental L N hN
  rw [zero]
  exact isAlgebraic_zero

/-- The first coordinate ring of the glued model is literally the regular
ring used for the Tate centers, as subrings of the Fourier field. -/
theorem finiteChart_eq : (affineRing L N hN).toSubring =
    (normalizedLine L (parameter L N hN)).toSubring := by
  let a := parameter L N hN
  let e := Polynomial.algEquivOfTranscendental L a (parameter_transcendental L N hN)
  have square : (algebraMap (line L a) (field L N hN)).comp e.toRingEquiv.toRingHom =
      algebraMap L[X] (field L N hN) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change (e (C c)).val = polynomialBase L N hN (C c)
      rw [polynomialBase_C, show e (C c) = algebraMap L (line L a) c from e.commutes c]
      rfl
    · change (e X).val = polynomialBase L N hN X
      rw [show e X = coordinate L a from Polynomial.algEquivOfTranscendental_apply_X _ _ _]
      rfl
  ext z
  exact e.toRingEquiv.isIntegral_iff square z

/-- Two affine charts of the normalization of the j-line at level N, glued
using the actual pair of functions j and 1/j. -/
def model : Scheme := glued L (parameter L N hN) (parameter_ne_zero L N hN)

universe u

def specIso (R S : Type u) [CommRing R] [CommRing S] (e : R ≃+* S) :
    Spec (.of R) ≅ Spec (.of S) := Scheme.Spec.mapIso e.symm.toCommRingCatIso.op

local instance : CommRing (normalizedLine L (parameter L N hN)) :=
  (normalizedLine L (parameter L N hN)).toCommRing

def finiteChartEquiv : affineRing L N hN ≃+* normalizedLine L (parameter L N hN) :=
  RingEquiv.subringCongr (finiteChart_eq L N hN)

/-- The original affine normalization embeds as the finite-j open chart. -/
def affineOpen : Spec (.of (affineRing L N hN)) ⟶ model L N hN :=
  (specIso (affineRing L N hN) (normalizedLine L (parameter L N hN)) (finiteChartEquiv L N hN)).hom ≫
    firstOpen L (parameter L N hN) (parameter_ne_zero L N hN)

instance : IsOpenImmersion (affineOpen L N hN) := by
  let e := specIso (affineRing L N hN) (normalizedLine L (parameter L N hN)) (finiteChartEquiv L N hN)
  exact IsOpenImmersion.comp e.hom
    (firstOpen L (parameter L N hN) (parameter_ne_zero L N hN))

end Level
end OggCES.J0.NormalizedCharts
