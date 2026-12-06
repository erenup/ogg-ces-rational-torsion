import OggCES.DyadicFourierFraction
import OggCES.LocalDivisorBounds

/-! # Applying the dyadic square criterion to an actual reduced Fourier fraction -/

noncomputable section
open PowerSeries
namespace OggCES.J0.DyadicFourier
open Weierstrass PadicDisc
private abbrev I := algebraMap (Weierstrass.Series 2) (Weierstrass.Frac 2)
private abbrev k := TateLevel.padicConstants 2

/-- Retain the p-adic scalar discarded when normalizing the unit of a
Weierstrass preparation. -/
private theorem prepared_series_scalar (a : Series) (ha : a ≠ 0) :
    ∃ c : ℚ_[2], c ≠ 0 ∧ I a = k c * (I ((prepare a ha).poly : Series) * I (preparedUnit a ha).val) := by
  let W := prepare a ha
  let t := Units.map constantCoeff.toMonoidHom W.unit
  let m := (2 : ℤ_[2])^W.content * t.val
  have mn : m ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) t.ne_zero
  refine ⟨algebraMap ℤ_[2] ℚ_[2] m,(IsFractionRing.injective ℤ_[2] ℚ_[2]).ne mn |>.trans_eq (map_zero _),?_⟩
  have scalar : k (algebraMap ℤ_[2] ℚ_[2] m) = I (C m) := IsFractionRing.lift_algebraMap _ _
  have recover : preparedUnit a ha * Units.map C.toMonoidHom t = W.unit := div_mul_cancel _ _
  have uv : (preparedUnit a ha).val * C t.val = W.unit.val := congrArg Units.val recover
  rw [scalar,← map_mul,← map_mul]
  apply congrArg I
  calc
    a = C ((2 : ℤ_[2])^W.content) * ((W.poly : Series) * W.unit.val) := W.equation
    _ = C m * ((W.poly : Series) * (preparedUnit a ha).val) := by rw [← uv,show C m = _ from C.map_mul ((2 : ℤ_[2])^W.content) t.val]; ring

private theorem reduced_ratio {F : Type*} [Field F] {z ca cb A B u ua ub P Q : F}
    (cbn : cb ≠ 0) (bn : B ≠ 0) (ubn : ub ≠ 0)
    (ratio : z * (cb * (B * ub)) = ca * (A * ua)) (units : u * ub = ua) (poly : P * B = A * Q) :
    z * Q = (ca/cb) * (u*P) := by
  have h : z * Q * cb = ca * (u * P) := by
    apply mul_right_cancel₀ (mul_ne_zero bn ubn)
    calc
      _ = (z * (cb * (B * ub))) * Q := by ring
      _ = ca * (A * ua) * Q := by rw [ratio]
      _ = ca * (u * ub) * (A * Q) := by rw [units]; ring
      _ = _ := by rw [← poly]; ring
  calc
    _ = (ca * (u * P))/cb := (eq_div_iff cbn).mpr h
    _ = _ := by ring

/-- The reduced distinguished numerator and denominator give the exact
identity needed in Lemma L2, with the canonical normalized unit of z. -/
theorem square_preparation_of_radical_pair (z : (Weierstrass.Frac 2)ˣ) (H : RadicalPair (fractionReduction z) 2) :
    let D := fractionReduction z
    ∃ c : ℚ_[2], c ≠ 0 ∧
      z.val * I (X^D.denOrder * (H.den : Series)^2) =
        k c * I ((unitPart z).val * (X^D.numOrder * (H.num : Series)^2)) := by
  intro D
  let a := num z
  let b := den z
  let A := (prepare a (num_ne z)).poly
  let B := (prepare b (den_ne z)).poly
  let ua := preparedUnit a (num_ne z)
  let ub := preparedUnit b (den_ne z)
  obtain ⟨ca,nca,eqA⟩ := prepared_series_scalar a (num_ne z)
  obtain ⟨cb,ncb,eqB⟩ := prepared_series_scalar b (den_ne z)
  refine ⟨ca/cb,div_ne_zero nca ncb,?_⟩
  have bn : I (B : Series) ≠ 0 := (IsFractionRing.injective Series _).ne
    (Polynomial.coe_eq_zero_iff.not.mpr (prepare b (den_ne z)).distinguished.monic.ne_zero) |>.trans_eq (map_zero _)
  have ubn : I ub.val ≠ 0 := (Units.map I.toMonoidHom ub).ne_zero
  have frac : I a / I b = z.val := (IsFractionRing.div_surjective Series z.val).choose_spec.choose_spec.2
  have ratio : z.val * (k cb * (I (B : Series) * I ub.val)) = k ca * (I (A : Series) * I ua.val) := by
    rw [←eqB,←eqA]
    have nb : I b ≠ 0 := (IsFractionRing.injective Series _).ne (den_ne z) |>.trans_eq (map_zero _)
    exact ((div_eq_iff nb).mp frac).symm
  have units : I (unitPart z).val * I ub.val = I ua.val := by
    rw [← map_mul]
    apply congrArg I
    change ((unitPart z * ub : (Series)ˣ) : Series) = ua.val
    apply congrArg Units.val
    rw [unitPart_ratio (num_ne z) (den_ne z) _ frac]
    exact div_mul_cancel _ _
  have poly : I (X^D.numOrder * (H.num : Series)^2) * I (B : Series) =
      I (A : Series) * I (X^D.denOrder * (H.den : Series)^2) := by
    have hc := D.eqn
    rw [← H.numPow,← H.denPow] at hc
    simpa only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,map_mul] using
      congrArg (fun P : Polynomial ℤ_[2] ↦ I (P : Series)) hc
  rw [map_div₀,map_mul I (unitPart z).val]
  exact reduced_ratio ((map_ne_zero k).mpr ncb) bn ubn ratio units poly

/-- With divisible punctured-disc orders, one vertical congruence gives
a square root of the normalized unit itself, and its dyadic pattern vanishes. -/
theorem unit_square_of_radical_pair_and_congruence (z : (Weierstrass.Frac 2)ˣ)
    (H : RadicalPair (fractionReduction z) 2) (w : localRing)
    (localEq : z.val = 1+4*algebraMap localRing (Weierstrass.Frac 2) w) :
    (∃ U : Series, constantCoeff U = 1 ∧ U^2 = (unitPart z).val) ∧ Weierstrass.pattern 2 (Additive.ofMul z) = 0 := by
  obtain ⟨c,nc,decomp⟩ := square_preparation_of_radical_pair z H
  have root := (normalized_square_in_fraction_field z.val c nc _ (constant_unitPart z) _ _ H.num H.den
    H.numDist H.denDist decomp w localEq).2
  exact ⟨root,(EulerRoot.padic_root_iff_pattern_zero 2 _ (constant_unitPart z)).mp root⟩

end OggCES.J0.DyadicFourier

