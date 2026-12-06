import OggCES.AffineHecke
import OggCES.CompactPrincipalConstants
import OggCES.ReciprocalNormDegree

/-! The forgetful norm on the two normalized charts and on all compact Weil divisors. -/

section
noncomputable section

namespace OggCES.J0.CompactForgetful
open GlobalTate NormalizedCharts IsDedekindDomain CompactWeil Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 1500
attribute [local instance] ReciprocalNormDegree.functionFieldStructure ReciprocalNormDegree.constants ReciprocalNormDegree.inverseComm
  ReciprocalNormDegree.invDomain ReciprocalNormDegree.invConstantAlg ReciprocalNormDegree.inverseToField
  ReciprocalNormDegree.lineComm ReciprocalNormDegree.lineToInverse ReciprocalNormDegree.invFraction
  ReciprocalNormDegree.lineModule ReciprocalNormDegree.invBaseModule
variable {M N : ℕ} (hm : M≠0) (hn : N≠0) [dvd : Fact (M∣N)]
local instance (L : ℕ) (hL : L≠0) : Algebra ℚ (field ℚ L hL) := (field ℚ L hL).toSubalgebra.algebra
local notation "Km" => field ℚ M hm
local notation "Kn" => field ℚ N hn
local notation "Sm" => ReciprocalNormDegree.inverseRing ℚ M hm
local notation "Sn" => ReciprocalNormDegree.inverseRing ℚ N hn
local notation "am" => parameter ℚ M hm
local notation "an" => parameter ℚ N hn

include dvd in
def fieldMap : Km →ₐ[ℚ] Kn :=
  (Forgetful.inclusion hm hn dvd.out).toRatAlgHom

theorem coordinate_compat : fieldMap hm hn am = an :=
  RingHom.congr_fun (Forgetful.polynomial_compat hm hn dvd.out) X

def liftLine {E F : Type*} [Field E] [Field F] [Algebra ℚ E] [Algebra ℚ F]
    (f : E →ₐ[ℚ] F) (a : E) (b : F) (eqn : f a=b) :
    normalizedLine ℚ a →+* normalizedLine ℚ b := by
  have le : line ℚ a ≤ (line ℚ b).comap f := by
    apply Algebra.adjoin_le
    intro x hx
    obtain rfl : x = a := hx
    change f _ ∈ line ℚ b
    rw [eqn]
    exact Algebra.self_mem_adjoin_singleton _ _
  let g := (f.toRingHom.comp (line ℚ a).val.toRingHom).codRestrict (line ℚ b) (fun x ↦ le x.property)
  exact (f.toRingHom.comp (normalizedLine ℚ a).toSubring.subtype).codRestrict (normalizedLine ℚ b)
    (fun x ↦ IsIntegral.map_of_comp_eq g f.toRingHom rfl x.property)

def inverseInclusion : Sm →+* Sn :=
  liftLine (fieldMap hm hn) am⁻¹ an⁻¹ ((map_inv₀ _ _).trans (congrArg Inv.inv (coordinate_compat hm hn)))

attribute [local instance] ReciprocalNormDegree.invRingAlg ReciprocalNormDegree.invFiniteRing
  ReciprocalNormDegree.invDedekind reciprocal_fraction_all

theorem polynomial_compat :
    (inverseInclusion hm hn).comp (algebraMap ℚ[X] Sm) = algebraMap ℚ[X] Sn := by
  apply Polynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  · apply Subtype.ext
    change fieldMap hm hn (ReciprocalNormDegree.polynomialToRing ℚ M hm X).val =
      (ReciprocalNormDegree.polynomialToRing ℚ N hn X).val
    rw [ReciprocalNormDegree.polynomialToRing_X,ReciprocalNormDegree.polynomialToRing_X]
    exact (map_inv₀ (fieldMap hm hn) am).trans (congrArg Inv.inv (coordinate_compat hm hn))

theorem finiteRing : (inverseInclusion hm hn).Finite := by
  apply RingHom.Finite.of_comp_finite (f:=algebraMap ℚ[X] Sm)
  rw [polynomial_compat]
  exact RingHom.finite_algebraMap.mpr (ReciprocalNormDegree.invFiniteRing ℚ N hn)

def chartPush {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    (f : R →+* S) (finite : f.Finite) : (HeightOneSpectrum S →₀ ℤ) →+ (HeightOneSpectrum R →₀ ℤ) :=
  letI := f.toAlgebra
  letI : Module.Finite R S := finite
  NormPushforward.pushDivisor R S

def inversePush : (HeightOneSpectrum Sn →₀ ℤ) →+ (HeightOneSpectrum Sm →₀ ℤ) :=
  chartPush (inverseInclusion hm hn) (finiteRing hm hn)

def unitNorm {K L : Type*} [Field K] [Field L] (i : K →+* L) : Lˣ →* Kˣ :=
  letI := i.toAlgebra
  Units.map (Algebra.norm K)

theorem chart_norm {R S K L : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [CommRing S] [IsDedekindDomain S] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    (f : R →+* S) (i : K →+* L) (finite : f.Finite) (fieldFinite : i.Finite)
    (compat : (algebraMap S L).comp f = i.comp (algebraMap R K)) (x : Lˣ) :
    NormPushforward.principal (R:=R) (unitNorm i x).val (unitNorm i x).ne_zero =
      chartPush f finite (NormPushforward.principal (R:=S) x.val x.ne_zero) := by
  let := f.toAlgebra
  let := i.toAlgebra
  let := (i.comp (algebraMap R K)).toAlgebra
  let : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq' compat.symm
  let : FiniteDimensional K L := fieldFinite
  let : Module.Finite R S := finite
  let : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    intro a b e
    apply (i.injective.comp (IsFractionRing.injective R K))
    change (i.comp (algebraMap R K)) a = (i.comp (algebraMap R K)) b
    rw [← compat]
    exact congrArg (algebraMap S L) e)
  exact NormPushforward.norm_principal_charZero R S K L x.val x.ne_zero

set_option maxHeartbeats 1300000 in
theorem inverse_norm (x : Knˣ) :
    NormPushforward.principal (R:=Sm) (unitNorm (Forgetful.inclusion hm hn dvd.out) x).val
        (unitNorm (Forgetful.inclusion hm hn dvd.out) x).ne_zero =
      inversePush hm hn (NormPushforward.principal (R:=Sn) x.val x.ne_zero) := by
  let i := Forgetful.inclusion hm hn dvd.out
  let f := inverseInclusion hm hn
  have sq : (algebraMap Sn Kn).comp f = i.comp (algebraMap Sm Km) := RingHom.ext fun _ ↦ rfl
  have ff : i.Finite := (Forgetful.finite_separable hm hn dvd.out).1
  exact chart_norm (R:=Sm) (S:=Sn) (K:=Km) (L:=Kn) f i (finiteRing hm hn) ff sq x

end OggCES.J0.CompactForgetful
