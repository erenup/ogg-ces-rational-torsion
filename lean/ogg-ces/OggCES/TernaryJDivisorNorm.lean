import OggCES.CubicRationalFactors
import OggCES.NormPushforward
import OggCES.ReciprocalRatFunc
import OggCES.ModularEquationDegree

/-! # Detecting the modular invariant on the rational open divisor

The norm from the affine normalization to the polynomial j-line sends
the divisor of j to the degree of the cover times the point j = 0. -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier CubicCharacter FourierDivisor GlobalTate NormPushforward WithZero
open scoped Polynomial
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

def jUnit (N : ℕ) : Functions N := Additive.ofMul (Units.mk0 (rationalJ N) (by
  intro h
  have z := gammaCube_rational N
  rw [h,map_zero] at z
  exact (pow_ne_zero 3 gammaGenerator_ne_zero) z))

def degreeAtZero {N : ℕ} (pos : 0 < N) :
    (IsDedekindDomain.HeightOneSpectrum (affineRing ℚ N pos.ne') →₀ ℤ) →+ ℤ :=
  (Finsupp.applyAddHom (ReciprocalRatFunc.origin ℚ)).comp (pushDivisor ℚ[X] (affineRing ℚ N pos.ne'))

theorem degreeAtZero_j {N : ℕ} (pos : 0 < N) :
    degreeAtZero pos (openDivisor pos.ne' (jUnit N)) = (CongruenceSubgroup.Gamma0 N).index := by
  let _ : NeZero N := ⟨pos.ne'⟩
  let F := field ℚ N pos.ne'
  let S := affineRing ℚ N pos.ne'
  let x := algebraMap (RatFunc ℚ) F RatFunc.X
  have nx : x ≠ 0 := (map_ne_zero _).mpr RatFunc.X_ne_zero
  have ex : function pos.ne' (jUnit N).toMul.val = x := by
    apply Subtype.ext
    change j ℚ = (rationalBase ℚ N pos.ne' RatFunc.X).val
    simpa only [polynomialBase,RingHom.comp_apply,RatFunc.algebraMap_X] using
      (polynomialBase_X ℚ N pos.ne').symm
  have div : openDivisor pos.ne' (jUnit N) = principal (R := S) x nx := by
    ext v
    change -log (v.valuation F (function pos.ne' _)) = -log (v.valuation F x)
    rw [ex]
  let _ : Module.IsTorsionFree ℚ[X] S := Module.isTorsionFree_iff_algebraMap_injective.mpr <|
    Function.Injective.of_comp (f := algebraMap S F) (by
      rw [← RingHom.coe_comp,← IsScalarTower.algebraMap_eq ℚ[X] S F,
        IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) F]
      exact (algebraMap (RatFunc ℚ) F).injective.comp (IsFractionRing.injective ℚ[X] (RatFunc ℚ)))
  let v := ReciprocalRatFunc.origin ℚ
  change pushDivisor ℚ[X] S (openDivisor pos.ne' (jUnit N)) v = _
  rw [div,← norm_principal_charZero ℚ[X] S (RatFunc ℚ) F]
  change -log (v.valuation (RatFunc ℚ) (Algebra.norm (RatFunc ℚ) (algebraMap (RatFunc ℚ) F RatFunc.X))) = _
  rw [Algebra.norm_algebraMap,map_pow,ReciprocalRatFunc.val_X,← exp_nsmul,log_exp]
  rw [ModularEquation.rational_field_degree pos]
  simp [Subgroup.index]

end OggCES.J0.TernaryUnits
