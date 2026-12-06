import OggCES.GammaOnePrimeCuspClassification
import OggCES.GammaOneHeckeCuspUnits

/-! # The Hecke relation at every good prime for all rational modular units of X₁(p) -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal
variable {p r ℓ : ℕ} [Fact p.Prime] [Fact r.Prime] [Fact ℓ.Prime]
local notation "F" => x1FunctionField p
local notation "ι" => rationalFunctionHom F

/-- The Hecke quotient of any rational modular unit at prime level is a rational constant. -/
theorem prime_unit_quotient_scalar (large : 5 ≤ p) (good : r.Coprime p) (f : Fˣ)
    (unit : ∀ v : GeometricPlace p, 0 ≤ v.ord (geometricJ p) → v.ord (ι f.val) = 0) :
    ∃ c : ℚˣ, quotient good f = Units.map (algebraMap ℚ F).toMonoidHom c := by
  obtain ⟨B,_,fixed,ord⟩ := exists_invariant_principal p f.ne_zero
  have vanish := theta_prime_invariant_cusp p large good B.val (fun v hv ↦ (ord v).trans (unit v hv)) fixed
  have orders (v : GeometricPlace p) : v.ord (ι (quotient good f).val) = v.ord (ι (1:Fˣ).val) := by
    rw [← quotient_divisor good f B.val ord,vanish]
    change (0:ℤ) = v.ord (ι 1)
    rw [map_one,v.ord_one]
  obtain ⟨c,eqn⟩ := equal_orders_rational_ratio p (quotient good f) 1 orders
  exact ⟨c,eqn.trans (mul_one _)⟩

/-- Lemma H at all good primes for any rational modular unit, including r=ℓ. -/
theorem prime_unit_hecke_step (large : 5 ≤ p) (good : r.Coprime p) (f : Fˣ)
    (unit : ∀ v : GeometricPlace p, 0 ≤ v.ord (geometricJ p) → v.ord (ι f.val) = 0) :
    ∀ n > 0, Fourier.pattern p ℓ (.ofMul f) (n*r) =
      Fourier.pattern p ℓ (.ofMul (translate p (ZMod.unitOfCoprime r good) f)) n := by
  obtain ⟨c,eqn⟩ := prime_unit_quotient_scalar large good f unit
  exact prime_step_of_zero good f (by rw [eqn,rational_scalar_pattern])

end OggCES.J1.HeckeRelation

