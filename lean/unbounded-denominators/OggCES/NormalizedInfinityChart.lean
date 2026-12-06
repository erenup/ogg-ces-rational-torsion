module

public import OggCES.NormalizedScalarChange
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.AlgebraicGeometry.Limits

/-! The integral closures of the two reciprocal affine charts of the j-line
and their common principal open in the Fourier function field. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.NormalizedCharts

open scoped Polynomial
open Polynomial

variable (k : Type*) [CommRing k] {F : Type*} [Field F] [Algebra k F]

def line (a : F) : Subalgebra k F := Algebra.adjoin k {a}
def torus (a : F) : Subalgebra k F := Algebra.adjoin k {a,a⁻¹}

theorem torus_inv (a : F) : torus k a⁻¹ = torus k a := by
  simp only [torus, inv_inv, Set.pair_comm]

def coordinate (a : F) : line k a := ⟨a,Algebra.self_mem_adjoin_singleton k a⟩

theorem line_le_torus (a : F) : line k a ≤ torus k a :=
  Algebra.adjoin_mono (by simp)

local instance lineToTorus (a : F) : Algebra (line k a) (torus k a) :=
  (Subalgebra.inclusion (line_le_torus k a)).toAlgebra

local instance torusTower (a : F) : IsScalarTower (line k a) (torus k a) F :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem clear_powers (a : F) (ha : a ≠ 0) {t : F} (ht : t ∈ torus k a) :
    ∃ n : ℕ, t * a ^ n ∈ line k a := by
  have h : a ∈ line k a := (coordinate k a).property
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨0, by simpa⟩
    · obtain rfl : x = _ := hx
      exact ⟨1, by simp [ha]⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [show (x+y)*a^(n+m) = (x*a^n)*a^m + (y*a^m)*a^n by rw [pow_add]; ring]
    exact (line k a).add_mem ((line k a).mul_mem hn ((line k a).pow_mem h m))
      ((line k a).mul_mem hm ((line k a).pow_mem h n))
  | mul x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [show (x*y)*a^(n+m) = (x*a^n)*(y*a^m) by rw [pow_add]; ring]
    exact (line k a).mul_mem hn hm

/-- The Laurent-coordinate ring in the common field is the localization of
the affine-coordinate ring at its parameter. -/
theorem torus_away (a : F) (ha : a ≠ 0) : IsLocalization.Away (coordinate k a) (torus k a) := by
  apply IsLocalization.Away.mk
  · refine isUnit_iff_exists_inv.mpr ⟨⟨a⁻¹, Algebra.subset_adjoin (by simp)⟩, ?_⟩
    exact Subtype.ext (mul_inv_cancel₀ ha)
  · intro t
    obtain ⟨n,hn⟩ := clear_powers k a ha t.property
    exact ⟨n, ⟨_,hn⟩,rfl⟩
  · intro x y e
    exact ⟨0, congrArg (fun z : line k a ↦ (coordinate k a)^0 * z) (Subtype.ext (congrArg (fun z : torus k a ↦ z.val) e))⟩

abbrev normalizedLine (a : F) := integralClosure (line k a) F
abbrev normalizedTorus (a : F) := integralClosure (torus k a) F

def normalizedCoordinate (a : F) : normalizedLine k a := algebraMap _ _ (coordinate k a)

local instance normalizedAlgebra (a : F) : Algebra (normalizedLine k a) (normalizedTorus k a) :=
  ((normalizedLine k a).toSubring.subtype.codRestrict _ (fun x ↦ x.property.tower_top)).toAlgebra

/-- Normalizing before restricting to the principal open gives the same
coordinate ring as normalizing the common Laurent chart. -/
theorem normalized_away (a : F) (ha : a ≠ 0) :
    IsLocalization.Away (normalizedCoordinate k a) (normalizedTorus k a) := by
  let := torus_away k a ha
  apply IsLocalization.Away.mk
  · refine isUnit_iff_exists_inv.mpr ⟨algebraMap (torus k a) (normalizedTorus k a)
      ⟨a⁻¹,Algebra.subset_adjoin (by simp)⟩, ?_⟩
    exact Subtype.ext (mul_inv_cancel₀ ha)
  · intro t
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Rₘ := torus k a) (Submonoid.powers (coordinate k a)) t.val t.property
    obtain ⟨n,hn⟩ := m.property
    refine ⟨n, ⟨_,hm⟩, ?_⟩
    apply Subtype.ext
    change t.val * a ^ n = m.val.val * t.val
    rw [← hn]
    exact mul_comm _ _
  · intro x y e
    exact ⟨0, congrArg (fun z : normalizedLine k a ↦ (normalizedCoordinate k a)^0 * z)
      (Subtype.ext (congrArg (fun z : normalizedTorus k a ↦ z.val) e))⟩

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
      rw [show e X = coordinate L a from Polynomial.algEquivOfTranscendental_apply_X _ _]
      rfl
  ext z
  exact e.toRingEquiv.isIntegral_iff square z

/-- Two affine charts of the normalization of the j-line at level N, glued
using the actual pair of functions j and 1/j. -/
def model : Scheme := glued L (parameter L N hN) (parameter_transcendental L N hN).ne_zero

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
    firstOpen L (parameter L N hN) (parameter_transcendental L N hN).ne_zero

instance : IsOpenImmersion (affineOpen L N hN) := by
  let e := specIso (affineRing L N hN) (normalizedLine L (parameter L N hN)) (finiteChartEquiv L N hN)
  exact IsOpenImmersion.comp e.hom
    (firstOpen L (parameter L N hN) (parameter_transcendental L N hN).ne_zero)

end Level
end OggCES.J0.NormalizedCharts
