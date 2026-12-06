import OggCES.GeometricOpenFiber
import OggCES.UpstreamModularFunctionField

/-!
# Tate-disc valuations on the base change of the modular function field

For each nonzero parameter of norm less than one, a single point of the affine
normalization computes the orders of all functions on the base-changed modular
curve. Its valuation preserves divisibility of rational open divisors.
-/

noncomputable section

namespace OggCES.J0.UpstreamModular

open GlobalTate IsDedekindDomain ModularCurve

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable (p : ℕ) [Fact p.Prime] (L : Type*) [NontriviallyNormedField L]
  [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [CharZero L] (N : ℕ) [NeZero N]

local notation "hn" => NeZero.ne N
local notation "Fₙ" => laurentBaseChange L (modularFunctionFieldFull N)
local notation "G" => field L N hn

/-- The normalized valuation at the unique centre agrees with the germ valuation
on the whole FLT function field and satisfies all rational open-divisor bounds. -/
theorem existsUnique_tate_center_of_baseChange (β : L) (hβ : β ≠ 0) (hb : ‖β‖ < 1) :
    let e := IntermediateField.equivOfEq (geometric_field L N)
    ∃! w : HeightOneSpectrum (affineRing L N hn),
      (∀ f : Fₙ, DiscCenter.germValuation β (LevelBaseChange.realization p L N hn β hb (e f)) =
        w.valuation G (e f)) ∧
      ∀ (x : IntegralFourier.jField N) (_ : x.val ≠ 0) (n : ℕ),
        FourierDivisor.OrdersDivisible hn x n →
        (n : ℤ) ∣ -WithZero.log
          (w.valuation G (FourierGalois.rationalInclusion L N hn (FourierDivisor.function hn x))) := by
  let e := IntermediateField.equivOfEq (geometric_field L N)
  obtain ⟨w, hw, unique⟩ := unique_center p L N hn β hβ hb
  refine ⟨w, ⟨fun f ↦ DFunLike.congr_fun hw (e f), ?_⟩, ?_⟩
  · intro x hx n orders
    exact (GeometricOpenFiber.fourier_orders_iff L N hn x hx n).mp orders w
  · intro v hv
    apply unique
    ext f
    obtain ⟨t, rfl⟩ := e.surjective f
    exact hv.1 t

/-- The order of the germ of a rational modular function at every nonzero
Tate parameter is divisible by each divisor of its open orders. -/
theorem dvd_tate_order_of_rational_divisor (β : L) (hβ : β ≠ 0) (hb : ‖β‖ < 1)
    (x : IntegralFourier.jField N) (hx : x.val ≠ 0) (n : ℕ)
    (orders : FourierDivisor.OrdersDivisible hn x n) :
    let e := IntermediateField.equivOfEq (geometric_field L N)
    let f : Fₙ := e.symm (FourierGalois.rationalInclusion L N hn (FourierDivisor.function hn x))
    (n : ℤ) ∣ -WithZero.log
      (DiscCenter.germValuation β (LevelBaseChange.realization p L N hn β hb (e f))) := by
  let e := IntermediateField.equivOfEq (geometric_field L N)
  obtain ⟨w, ⟨value, multiples⟩, _⟩ := existsUnique_tate_center_of_baseChange p L N β hβ hb
  dsimp only
  rw [value, e.apply_symm_apply]
  exact multiples x hx n orders

end OggCES.J0.UpstreamModular
