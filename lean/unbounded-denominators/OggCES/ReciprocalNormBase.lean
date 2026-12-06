module

public import OggCES.ReciprocalRatFunc
public import OggCES.RegularNormalizedModel
public import OggCES.ReciprocalScalarChange
public import OggCES.NormPushforward

/-! Pushforward at the reciprocal origin for the normalization in the Fourier function field.
The two norms use the same extension field with the two indicated base-field embeddings. -/

@[expose] public section
noncomputable section

set_option synthInstance.maxHeartbeats 1200
set_option maxHeartbeats 30000

namespace OggCES.J0.ReciprocalNormDegree

open NormalizedCharts GlobalTate Polynomial IsDedekindDomain
open scoped Polynomial

variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)

local notation "Eₙ" => field k N hn
local notation "a" => parameter k N hn

local instance functionFieldStructure : Field Eₙ := (field k N hn).toField
local instance constants : Algebra k Eₙ := (field k N hn).toSubalgebra.algebra

abbrev inverseRing := normalizedLine k a⁻¹

local instance lineComm : CommRing (line k a⁻¹) := (line k a⁻¹).toCommRing
local instance inverseComm : CommRing (inverseRing k N hn) := (normalizedLine k a⁻¹).toCommRing
local instance lineToInverse : Algebra (line k a⁻¹) (inverseRing k N hn) := (normalizedLine k a⁻¹).algebra
local instance lineModule : Module (line k a⁻¹) (inverseRing k N hn) := (lineToInverse k N hn).toModule
local instance inverseToField : Algebra (inverseRing k N hn) Eₙ := (normalizedLine k a⁻¹).toSubring.subtype.toAlgebra

local instance invConstantAlg : Algebra k (inverseRing k N hn) := ((normalizedLine k a⁻¹).restrictScalars k).algebra
local instance invDomain : IsDomain (inverseRing k N hn) := (normalizedLine k a⁻¹).isDomain

theorem inv_trans : Transcendental k a⁻¹ :=
  fun h ↦ parameter_transcendental k N hn (IsAlgebraic.inv_iff.mp h)

def lineEquiv : k[X] ≃ₐ[k] line k a⁻¹ :=
  Polynomial.algEquivOfTranscendental k a⁻¹ (inv_trans k N hn)

/-- The actual inclusion of the reciprocal polynomial coordinate into its normalized ring. -/
def polynomialToRing : k[X] →+* inverseRing k N hn :=
  (algebraMap (line k a⁻¹) _).comp (lineEquiv k N hn).toRingHom

@[simp] theorem polynomialToRing_X :
    polynomialToRing k N hn X = normalizedCoordinate k a⁻¹ := by
  change algebraMap (line k a⁻¹) _ ((lineEquiv k N hn) X) = _
  rw [show (lineEquiv k N hn) X = coordinate k a⁻¹ from Polynomial.algEquivOfTranscendental_apply_X ..]
  rfl

/-- The rational parameter of the reciprocal chart sends X to 1/j. -/
def rationalToField : RatFunc k →+* Eₙ := (rationalBase k N hn).comp (ReciprocalRatFunc.sigma k).toRingHom

theorem old_X : rationalBase k N hn RatFunc.X = a := by
  change _ = rationalBase k N hn (algebraMap k[X] (RatFunc k) X)
  rw [RatFunc.algebraMap_X]

@[simp] theorem rationalToField_X : rationalToField k N hn RatFunc.X = a⁻¹ := by
  change rationalBase k N hn (ReciprocalRatFunc.sigma k RatFunc.X) = _
  rw [ReciprocalRatFunc.sigma_X,map_inv₀,old_X]

theorem reciprocal_square :
    (rationalToField k N hn).comp (ReciprocalRatFunc.sigma k).toRingHom = rationalBase k N hn := by
  apply RingHom.ext
  intro x
  exact congrArg (rationalBase k N hn) (ReciprocalRatFunc.sigma_sigma k x)

theorem polynomial_square :
    (algebraMap (inverseRing k N hn) Eₙ).comp (polynomialToRing k N hn) =
      (rationalToField k N hn).comp (algebraMap k[X] (RatFunc k)) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    change ((lineEquiv k N hn (C c)).val : Eₙ) =
      rationalBase k N hn (ReciprocalRatFunc.sigma k (algebraMap k[X] (RatFunc k) (C c)))
    rw [RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C,(ReciprocalRatFunc.sigma k).commutes]
    have hc := polynomialBase_C k N hn c
    change rationalBase k N hn (algebraMap k[X] (RatFunc k) (C c)) = _ at hc
    rw [RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C] at hc
    rw [hc,show lineEquiv k N hn (C c) = algebraMap k (line k a⁻¹) c from (lineEquiv k N hn).commutes c]
    rfl
  · change (polynomialToRing k N hn X).val = rationalToField k N hn (algebraMap k[X] (RatFunc k) X)
    rw [polynomialToRing_X,RatFunc.algebraMap_X,rationalToField_X]
    rfl

section Original
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

def originalNorm : Eₙ →* RatFunc k := Algebra.norm (RatFunc k)

theorem originalNorm_ne_zero (x : Eₙ) (hx : x ≠ 0) : originalNorm k N hn x ≠ 0 :=
  ((isUnit_iff_ne_zero.mpr hx).map (originalNorm k N hn)).ne_zero

local instance invFraction : IsFractionRing (inverseRing k N hn) Eₙ := by
  let _ : IsFractionRing (normalizedLine k a) Eₙ :=
    IsFractionRing.of_ringEquiv_left (K := Eₙ) (finiteChartEquiv k N hn).symm (fun _ ↦ rfl)
  exact reciprocal_fractionField k a (parameter_transcendental k N hn).ne_zero

end Original

local instance invRatAlg : Algebra (RatFunc k) Eₙ := (rationalToField k N hn).toAlgebra
local instance invPolyAlg : Algebra k[X] Eₙ := ((rationalToField k N hn).comp (algebraMap k[X] (RatFunc k))).toAlgebra
local instance invRingAlg : Algebra k[X] (inverseRing k N hn) := (polynomialToRing k N hn).toAlgebra

local instance invBaseModule : Module k[X] (inverseRing k N hn) := (invRingAlg k N hn).toModule
local instance invRatModule : Module (RatFunc k) Eₙ := (invRatAlg k N hn).toModule
local instance invFieldModule : Module k[X] Eₙ := (invPolyAlg k N hn).toModule
local instance invConstModule : Module k (inverseRing k N hn) := (invConstantAlg k N hn).toModule

local instance invConstantTower : IsScalarTower k k[X] (inverseRing k N hn) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    apply Subtype.ext
    change algebraMap k Eₙ c = (lineEquiv k N hn (C c)).val
    rw [show lineEquiv k N hn (C c) = algebraMap k (line k a⁻¹) c from (lineEquiv k N hn).commutes c]
    rfl

local instance invTowerRat : IsScalarTower k[X] (RatFunc k) Eₙ := IsScalarTower.of_algebraMap_eq' rfl
local instance invTowerRing : IsScalarTower k[X] (inverseRing k N hn) Eₙ :=
  IsScalarTower.of_algebraMap_eq' (R := k[X]) (S := inverseRing k N hn) (A := Eₙ) (polynomial_square k N hn).symm

end OggCES.J0.ReciprocalNormDegree
