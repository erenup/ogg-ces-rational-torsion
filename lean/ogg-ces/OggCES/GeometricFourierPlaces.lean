import OggCES.UpstreamTateBaseChange
import Definitions.Def_AlgebraicCurve_RatFuncPlaces

/-!
# Orders on the scalar-extended modular function field

A point of the normalized finite-j chart defines a place of the modular
function field used by FLT. Its order on every Fourier function agrees with
the normalized valuation on that chart.
-/

noncomputable section

namespace OggCES.J0.UpstreamModular

open AlgebraicCurve GlobalTate IsDedekindDomain ModularCurve

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable (L : Type*) [Field L] [CharZero L] (N : ℕ) [NeZero N]

local notation "hn" => NeZero.ne N
local notation "G" => field L N hn
local notation "Fₙ" => laurentBaseChange L (modularFunctionFieldFull N)

/-- A rational Fourier function in the FLT function field after change of constants. -/
def geometricFourierFunction (x : IntegralFourier.jField N) : Fₙ :=
  (IntermediateField.equivOfEq (geometric_field L N)).symm
    (FourierGalois.rationalInclusion L N hn (FourierDivisor.function hn x))

theorem coe_geometricFourierFunction (x : IntegralFourier.jField N) :
    (geometricFourierFunction L N x : LaurentSeries L) =
      coeffEmb L (JFourier.asLaurent ℚ x.val) := by
  rw [coeffEmb_eq]
  rfl

private theorem transfer_place {k E : Type*} [Field k] [Field E] [Algebra k E]
    {A B : IntermediateField k E} (e : A = B) (v : Place k B) :
    ∃ w : Place k A, ∀ x : B, w.ord ((IntermediateField.equivOfEq e).symm x) = v.ord x := by
  subst B
  exact ⟨v, fun _ ↦ rfl⟩

/-- The chart point gives a place of the entire scalar-extended modular function field. -/
theorem exists_place_of_finite_chart (w : HeightOneSpectrum (affineRing L N hn)) :
    ∃ v : Place L Fₙ, ∀ f : G,
      v.ord ((IntermediateField.equivOfEq (geometric_field L N)).symm f) =
        -WithZero.log (w.valuation G f) := by
  let : Algebra L (affineRing L N hn) := (PlaneNormalization.regular L N hn).algebra
  let : IsScalarTower L (affineRing L N hn) G :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let a := Place.ofHeightOneSpectrum (K := L) (F := G) w
  obtain ⟨s, hs⟩ := w.valuation_exists_uniformizer G
  obtain ⟨t, ht⟩ := a.heightOneSpectrum.valuation_exists_uniformizer G
  have same : w.valuation G = a.adicValuation := DiscCenter.equal_normalized _ _
    (Place.isEquiv_adicValuation_ofHeightOneSpectrum (K := L) (F := G) w) s t hs ht
  obtain ⟨v, hv⟩ := transfer_place (geometric_field L N) a
  exact ⟨v, fun f ↦ (hv f).trans (by rw [same]; rfl)⟩

/-- Place orders on the geometric modular function imply the rational
open-divisor hypothesis of the bounded-denominator argument. -/
theorem fourier_orders_of_geometric_places (x : IntegralFourier.jField N)
    (hx : x.val ≠ 0) (n : ℕ)
    (orders : ∀ v : Place L Fₙ, (n : ℤ) ∣ v.ord (geometricFourierFunction L N x)) :
    FourierDivisor.OrdersDivisible hn x n := by
  apply (GeometricOpenFiber.fourier_orders_iff L N hn x hx n).mpr
  intro w
  obtain ⟨v, hv⟩ := exists_place_of_finite_chart L N w
  rw [← hv]
  exact orders v

end OggCES.J0.UpstreamModular
