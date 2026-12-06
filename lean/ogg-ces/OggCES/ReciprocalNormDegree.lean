import OggCES.ReciprocalNormBase

/-! The residue-degree-weighted norm coefficient at the inverse-j origin. -/

section
noncomputable section

namespace OggCES.J0.ReciprocalNormDegree
open NormalizedCharts GlobalTate Polynomial IsDedekindDomain
open scoped Polynomial
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "Eₙ" => field k N hn
local notation "a" => parameter k N hn

attribute [local instance] functionFieldStructure constants lineComm inverseComm lineToInverse lineModule
  inverseToField invConstantAlg invDomain invFraction invRatAlg invPolyAlg invRingAlg invBaseModule
  invRatModule invFieldModule invConstModule invConstantTower invTowerRat invTowerRing

set_option synthInstance.maxHeartbeats 1200
set_option maxHeartbeats 160000

private theorem finite_change_of_base {A B E : Type*} [Field A] [Field B] [Field E]
    (i : A →+* E) (j : B →+* E) (e : A ≃+* B)
    (square : j.comp e.toRingHom = i)
    (finite : @Module.Finite A E _ _ i.toAlgebra.toModule) :
    @Module.Finite B E _ _ j.toAlgebra.toModule := by
  apply @Module.Finite.of_equiv_equiv A E B E _ _ _ _ i.toAlgebra j.toAlgebra
    e (RingEquiv.refl E) _ finite
  exact square.trans (RingHom.id_comp i).symm

local instance invFiniteK : FiniteDimensional (RatFunc k) Eₙ :=
  finite_change_of_base (rationalBase k N hn) (rationalToField k N hn)
    (ReciprocalRatFunc.sigma k).toRingEquiv (reciprocal_square k N hn)
    (GlobalTate.finiteField k N hn)

local instance invDedekind : IsDedekindDomain (inverseRing k N hn) :=
  chart_dedekind k N hn _ (inv_trans k N hn)

local instance invFiniteRing : Module.Finite k[X] (inverseRing k N hn) := by
  let _ := level_chart_finite k N hn _ (inv_trans k N hn)
  apply RingHom.finite_algebraMap.mp
  exact (RingHom.finite_algebraMap (A := line k a⁻¹) (B := inverseRing k N hn)).mpr
    inferInstance |>.comp (RingHom.Finite.of_surjective _ (lineEquiv k N hn).surjective)

local instance invTorsionFree : Module.IsTorsionFree k[X] (inverseRing k N hn) := by
  apply Module.isTorsionFree_iff_algebraMap_injective.mpr
  intro x y h
  apply (lineEquiv k N hn).injective
  apply Subtype.ext
  exact congrArg (fun w : inverseRing k N hn ↦ (w.val : Eₙ)) h

attribute [local instance] invFraction

def inverseNorm : Eₙ →* RatFunc k := Algebra.norm (RatFunc k)

theorem inverseNorm_eq (x : Eₙ) :
    inverseNorm k N hn x = ReciprocalRatFunc.sigma k (originalNorm k N hn x) :=
  (@Algebra.norm_eq_of_ringEquiv _ _ _ _ _ _ (GlobalTate.ratAlg k N hn) (invRatAlg k N hn)
    (ReciprocalRatFunc.sigma k).toRingEquiv (reciprocal_square k N hn) x).symm

abbrev push :=
  NormPushforward.pushDivisor k[X] (inverseRing k N hn)

abbrev principal (x : Eₙ) (hx : x ≠ 0) :=
  NormPushforward.principal (R := inverseRing k N hn) x hx

theorem push_order (x : Eₙ) (hx : x ≠ 0) :
    push k N hn (principal k N hn x hx) (ReciprocalRatFunc.origin k) =
      -(originalNorm k N hn x).intDegree := by
  have e := @NormPushforward.norm_principal_charZero k[X] (inverseRing k N hn) _ _
    (inverseComm k N hn) (invDedekind k N hn) (invRingAlg k N hn) (invFiniteRing k N hn)
    (invTorsionFree k N hn) (RatFunc k) Eₙ _ (functionFieldStructure k N hn) _ _
    (inverseToField k N hn) (invFraction k N hn) (invPolyAlg k N hn) (invRatAlg k N hn)
    (invTowerRat k N hn) (invTowerRing k N hn) (invFiniteK k N hn) _ x hx
  refine (DFunLike.congr_fun e (ReciprocalRatFunc.origin k)).symm.trans ?_
  change -WithZero.log ((ReciprocalRatFunc.origin k).valuation (RatFunc k) (inverseNorm k N hn x)) = _
  rw [inverseNorm_eq,ReciprocalRatFunc.order_sigma k _ (originalNorm_ne_zero k N hn x hx)]

end OggCES.J0.ReciprocalNormDegree
