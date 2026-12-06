import OggCES.GammaOneYangHeckeEuler
import OggCES.GammaOneHeckeFourierNorm

/-! # The cyclotomic Fourier norm of a powered Yang factor -/

noncomputable section
namespace OggCES.J1.Yang

open PowerSeries OggCES.J0 IntegralFourier ModularCurve OggCES.J1.GoodHecke OggCES.J1.Cuspidal
open OggCES.J1.HeckeRelation

private abbrev coefficientMap := algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))

/-- Raising to r removes the scalar coming from rotating the Laurent monomial.
The normalized integral series acquires precisely the divided cyclotomic norm. -/
private theorem rotated_laurent_product {r : ℕ} (prime : r.Prime) (ζ : ℂˣ) (primitive : IsPrimitiveRoot ζ.val r)
    (m : ℤ) (u : (PowerSeries ℤ)ˣ) (hu : constantCoeff u.val = 1) :
    (∏ j ∈ Finset.range r, rotateFraction (ζ^j) (RationalUnit.integralFraction m u))^r =
    (specialize ℂ (substitute r prime.ne_zero ((algebraMap (PowerSeries ℤ) K X)^m *
      algebraMap (PowerSeries ℤ) K (EulerRoot.dividedNorm r u.val))))^r := by
  let Xc := coefficientMap (X : PowerSeries ℂ)
  let term (j : ℕ) := coefficientMap (rescale (ζ.val^j) (u.val.map (Int.castRingHom ℂ)))
  have each (j : ℕ) : (rotateFraction (ζ^j) (RationalUnit.integralFraction m u))^r = (Xc^m)^r * (term j)^r := by
    let z := coefficientMap (C (ζ.val^j))
    have root : z^r = 1 := by
      change (coefficientMap (C (ζ.val^j)))^r = 1
      rw [← map_pow,← map_pow,pow_right_comm,primitive.pow_eq_one,one_pow,map_one,map_one]
    have phase : (z^m)^r = 1 := by
      rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,root,one_zpow]
    change (rotateFraction (ζ^j) ((algebraMap (PowerSeries ℤ) K X)^m * algebraMap _ K u.val))^r = _
    rw [map_mul,map_zpow₀,rotateFraction_series,rotateFraction_series,map_X,rescale_X,map_mul,Units.val_pow_eq_pow_val]
    change ((z*Xc)^m * term j)^r = _
    rw [mul_zpow,mul_pow,mul_pow,phase,one_mul]
  have unitProduct : (∏ j ∈ Finset.range r, term j) =
      coefficientMap ((expand r prime.ne_zero (EulerRoot.dividedNorm r u.val)).map (Int.castRingHom ℂ)) := by
    rw [EulerRoot.expand_dividedNorm,EulerRoot.map_integralTranslatedProduct _ _ prime primitive u.val hu,
      EulerRoot.translatedProduct_apply,map_prod]
  rw [← Finset.prod_pow,Finset.prod_congr rfl (fun j _ ↦ each j),Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_range,Finset.prod_pow,unitProduct]
  simp only [map_mul,map_zpow₀,substitute_series,expand_X,specialize_series,map_pow,map_X,mul_pow]
  change ((Xc^m)^r)^r * _ = ((Xc^r)^m)^r * _
  rw [← zpow_natCast (Xc^m),← zpow_mul,← zpow_natCast Xc,← zpow_mul,mul_comm m (r:ℤ)]

private theorem substituted_laurent_times_norm {r : ℕ} (pos : 0<r) (m n : ℤ)
    (u v : (PowerSeries ℤ)ˣ)
    (unitEq : expand r pos.ne' v.val * EulerRoot.dividedNorm r u.val = u.val * v.val^r) :
    substitute r pos.ne' (RationalUnit.integralFraction n v) *
        ((algebraMap (PowerSeries ℤ) K X)^m * algebraMap _ K (EulerRoot.dividedNorm r u.val)) =
      RationalUnit.integralFraction m u * (RationalUnit.integralFraction n v)^r := by
  let q := algebraMap (PowerSeries ℤ) K X
  have powers : (q^r)^n = (q^n)^r := by
    rw [← zpow_natCast q,← zpow_mul,← zpow_natCast (q^n),← zpow_mul,mul_comm]
  have h := congrArg (algebraMap (PowerSeries ℤ) K) unitEq
  simp only [map_mul,map_pow] at h
  simp only [RationalUnit.integralFraction,map_mul,map_zpow₀,substitute_series,expand_X,map_pow,mul_pow]
  change (q^r)^n * _ * (q^m * _) = q^m * _ * ((q^n)^r * _)
  rw [powers]
  linear_combination (q^n)^r * q^m * h

/-- On the actual X₁(N), the Hecke quotient of E_a^(12N) is an r-th root of
unity. All its geometric orders therefore vanish, at cusps of every width. -/
theorem hecke_quotient_basis_pow {N r : ℕ} [NeZero N] [Fact r.Prime] (odd : Odd N)
    (good : r.Coprime N) (a : ↥(indices N)) : (quotient good (basisUnit odd a))^r = 1 := by
  have pr := (Fact.out : r.Prime)
  obtain ⟨b,diamond,steps⟩ := exists_basis_hecke_translate odd a good pr.pos
  let f := basisUnit odd a
  let v := basisUnit odd b
  let F := Fourier.fraction N
  let S := substitute r pr.ne_zero
  let t := F (onFunctions good f.val)
  let u₀ := integerUnit N (singlePower N a.val)
  let v₀ := integerUnit N (singlePower N b.val)
  let m := infinityOrder N (singlePower N a.val)
  let n := infinityOrder N (singlePower N b.val)
  let y : K := (algebraMap (PowerSeries ℤ) K X)^m * algebraMap _ K (EulerRoot.dividedNorm r u₀.val)
  have ef : F f.val = RationalUnit.integralFraction m u₀ := fraction_rationalFunction N odd _ _
  have ev : F v.val = RationalUnit.integralFraction n v₀ := fraction_rationalFunction N odd _ _
  have unitEq := hecke_product_of_exponents r pr.pos _ _ steps
  have prod : S (F v.val)*y = F f.val*(F v.val)^r := by
    rw [ef,ev]
    exact substituted_laurent_times_norm pr.pos m n u₀ v₀ (by simpa only [u₀,v₀,integerUnit_val] using unitEq)
  let ζ := Units.mk0 (OggCES.J0.RationalTranslation.phase r)
    ((OggCES.J0.RationalTranslation.phase_primitive pr.pos).ne_zero pr.ne_zero)
  have norm := complex_norm_identity good f
  rw [diamond] at norm
  change specialize ℂ (S (t/S (F v.val))) =
    ∏ j ∈ Finset.range r, rotateFraction (ζ^j) (F f.val) at norm
  rw [ef] at norm
  have np : (t/S (F v.val))^r = y^r := by
    apply S.injective
    apply (specialize ℂ).injective
    rw [map_pow,map_pow,map_pow,map_pow,norm]
    exact rotated_laurent_product pr ζ (OggCES.J0.RationalTranslation.phase_primitive pr.pos) m u₀ (by simp [u₀])
  have nv : S (F v.val) ≠ 0 := (map_ne_zero S).mpr ((map_ne_zero F).mpr v.ne_zero)
  have ht : t^r = (F f.val*(F v.val)^r)^r := by
    rw [← prod,mul_pow,← np,div_pow,mul_div_cancel₀ _ (pow_ne_zero r nv)]
  apply Units.ext
  apply F.injective
  simp only [Units.val_pow_eq_pow_val,Units.val_one,quotient,Units.val_div_eq_div_val,Units.val_mul]
  change F (((onFunctions good f.val) / (f.val*(Diamond.pullback N (ZMod.unitOfCoprime r good) f.val)^r))^r) = F 1
  rw [diamond,map_pow,map_div₀,map_mul,map_pow,div_pow,ht,map_one]
  exact div_self (pow_ne_zero r (mul_ne_zero ((map_ne_zero F).mpr f.ne_zero) (pow_ne_zero _ ((map_ne_zero F).mpr v.ne_zero))))

end OggCES.J1.Yang

