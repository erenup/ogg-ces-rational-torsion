/-
SPDX-License-Identifier: Apache-2.0
-/
import OggCES.EulerRoot
import OggCES.J0
import Mathlib.FieldTheory.KummerExtension

/-! # Euler coordinates under the degeneracy maps -/

section
noncomputable section

namespace OggCES.J0.EulerRoot

open PowerSeries

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Insert zero exponents at the positive indices not divisible by r. -/
def expandExponents (r : ℕ) (e : ℕ → R) (i : ℕ) : R :=
  if r ∣ i+1 then e ((i+1)/r-1) else 0

private theorem expand_factor (r : ℕ) (hr : r ≠ 0) (e : R) (n : ℕ) :
    expand r hr (factor n e) = factor (r*(n+1)-1) e := by
  have hpos : 0 < r*(n+1) := Nat.mul_pos (Nat.pos_of_ne_zero hr) (Nat.succ_pos n)
  simp only [factor, ← expand_mul]
  simp only [Nat.sub_add_cancel hpos]

private theorem expand_partialProduct (r : ℕ) (hr : r ≠ 0) (e : ℕ → R) (n : ℕ) :
    expand r hr (partialProduct e n) = partialProduct (expandExponents r e) (r*n) := by
  have hrp := Nat.pos_of_ne_zero hr
  let idx := fun j : ℕ ↦ r*(j+1)-1
  have idx_succ (j) : idx j+1 = r*(j+1) :=
    Nat.sub_add_cancel (Nat.mul_pos hrp (Nat.succ_pos j))
  have at_idx (j) : factor (idx j) (expandExponents r e (idx j)) = expand r hr (factor j (e j)) := by
    rw [expandExponents, idx_succ]
    simp [expand_factor, Nat.mul_div_cancel_left _ hrp, idx]
  simp only [partialProduct, map_prod]
  apply Finset.prod_bij_ne_one (fun j _ _ ↦ idx j)
  · intro j hj _
    have h : r*(j+1) ≤ r*n := Nat.mul_le_mul_left r (Finset.mem_range.mp hj)
    exact Finset.mem_range.mpr (by have := idx_succ j; omega)
  · intro a _ _ b _ _ hab
    have h := congrArg (fun j ↦ j+1) hab
    simp only [idx_succ, Nat.mul_right_inj hr] at h
    omega
  · intro i hi hne
    by_cases hd : r ∣ i+1
    · have hprod := Nat.mul_div_cancel' hd
      have hpos : 0 < (i+1)/r := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) hd) hrp
      let j := (i+1)/r-1
      have hj : j+1 = (i+1)/r := Nat.sub_add_cancel hpos
      have hidx : idx j = i := by have := idx_succ j; rw [hj, hprod] at this; omega
      have bound : j < n := by
        have hn := Finset.mem_range.mp hi
        have hmul : r*(j+1) ≤ r*n := by rw [hj,hprod]; omega
        exact Nat.le_of_mul_le_mul_left hmul hrp
      refine ⟨j, Finset.mem_range.mpr bound, ?_, hidx⟩
      rw [← at_idx, hidx]
      exact hne
    · exact (hne (by simp [expandExponents, hd])).elim
  · intro j _ _
    exact (at_idx j).symm

/-- Substitution of X^r into an Euler product reindexes all its factors. -/
theorem expand_product (r : ℕ) (hr : r ≠ 0) (e : ℕ → R) :
    expand r hr (product e) = product (expandExponents r e) := by
  ext n
  have hn : n ≤ r*n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hr)
  rw [← coeff_prefix_stable _ hn, ← expand_partialProduct r hr e n]
  by_cases hd : r ∣ n
  · obtain ⟨k,rfl⟩ := hd
    simp only [coeff_expand_mul]
    exact (coeff_prefix_stable _ (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hr))).symm
  · simp [coeff_expand_of_not_dvd _ _ _ hd]

theorem exponents_expand (r : ℕ) (hr : r ≠ 0) (f : PowerSeries R) (hf : constantCoeff f = 1) :
    exponents (expand r hr f) = expandExponents r (exponents f) := by
  conv_lhs => rw [← product_exponents f hf, expand_product, exponents_product]

/-- Pullback by q ↦ q^r acts on p-adic Euler patterns by the degeneracy operator Bᵣ. -/
theorem pattern_expand (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0)
    (f : PowerSeries ℤ_[p]) (hf : constantCoeff f = 1) :
    pattern p (expand r hr f) = patternB r (pattern p f) := by
  funext n
  cases n with
  | zero => simp [pattern, patternB]
  | succ n =>
    simp only [pattern, exponents_expand r hr f hf, expandExponents, patternB]
    split_ifs with hd
    · have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd) (Nat.pos_of_ne_zero hr)
      generalize (n+1)/r = k at hpos ⊢
      cases k <;> simp_all
    · exact map_zero _

/-- Product of the series f(ζʲX) for j running from zero to r−1. -/
def translatedProduct {A : Type*} [CommRing A] (r : ℕ) (ζ : A) : PowerSeries A →* PowerSeries A :=
  ∏ j ∈ Finset.range r, (rescale (ζ ^ j)).toMonoidHom

theorem translatedProduct_apply {A : Type*} [CommRing A] (r : ℕ) (ζ : A) (f : PowerSeries A) :
    translatedProduct r ζ f = ∏ j ∈ Finset.range r, rescale (ζ^j) f := by
  simp [translatedProduct, MonoidHom.finsetProd_apply]

theorem map_translatedProduct {A B : Type*} [CommRing A] [CommRing B] (i : A →+* B)
    (r : ℕ) (ζ : A) (f : PowerSeries A) :
    PowerSeries.map i (translatedProduct r ζ f) = translatedProduct r (i ζ) (PowerSeries.map i f) := by
  simp [translatedProduct_apply, ← rescale_map, ← map_pow]

theorem map_factor {A : Type*} [CommRing A] [BinomialRing A] (ι : R →+* A) (i : ℕ) (a : R) :
    PowerSeries.map ι (factor i a) = factor i (ι a) := by
  simp only [factor, map_expand, ← rescale_map, map_neg, map_one]
  congr 1
  congr 1
  ext j
  simp [Ring.map_choose, smul_eq_mul]

theorem map_product {A : Type*} [CommRing A] [BinomialRing A] (ι : R →+* A) (e : ℕ → R) :
    PowerSeries.map ι (product e) = product (fun i ↦ ι (e i)) := by
  ext n
  rw [coeff_map, ← coeff_prefix_stable e (le_refl n), ← coeff_prefix_stable _ (le_refl n), ← coeff_map]
  simp [partialProduct, map_factor]

private theorem rescale_expand {A : Type*} [CommRing A] (z : A) (d : ℕ) (hd : d ≠ 0) (f : PowerSeries A) :
    rescale z (expand d hd f) = expand d hd (rescale (z^d) f) := by
  ext n
  by_cases h : d ∣ n
  · obtain ⟨k,rfl⟩ := h
    simp [coeff_rescale, pow_mul]
  · simp [coeff_rescale, coeff_expand_of_not_dvd _ _ _ h]

private theorem translatedProduct_factor_dvd (r : ℕ) (ζ : R) (hz : ζ^r = 1)
    (i : ℕ) (a : R) (hi : r ∣ i+1) :
    translatedProduct r ζ (factor i a) = (factor i a)^r := by
  obtain ⟨k,hk⟩ := hi
  rw [translatedProduct_apply]
  have h (j : ℕ) : rescale (ζ^j) (factor i a) = factor i a := by
    rw [factor, rescale_expand, pow_right_comm ζ j (i+1)]
    have hone : ζ^(i+1) = 1 := by rw [hk, pow_mul, hz, one_pow]
    simp [hone, rescale_one]
  simp [h]

private theorem translatedProduct_linear {S : Type*} [Field S] (r : ℕ) (hr : r.Prime)
    {ζ : S} (hz : IsPrimitiveRoot ζ r) (d : ℕ) (hd : ¬ r ∣ d) :
    translatedProduct r ζ (1-X^d) = 1-X^(r*d) := by
  have prim : IsPrimitiveRoot (C (ζ^d) : PowerSeries S) r :=
    (hz.pow_of_coprime d ((hr.coprime_iff_not_dvd.mpr hd).symm)).map_of_injective C_injective
  have hprod := X_pow_sub_C_eq_prod prim hr.pos (rfl : (X ^ d : PowerSeries S)^r = _)
  have h := congrArg (Polynomial.eval (1 : PowerSeries S)) hprod
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, one_pow] at h
  rw [translatedProduct_apply, ← Nat.mul_comm d r, pow_mul, h]
  apply Finset.prod_congr rfl
  intro j _
  simp only [map_sub, map_one, map_pow, rescale_X, mul_pow]
  rw [pow_right_comm (C ζ) j d]

/-- A polynomial identity may be checked at all nonnegative integral exponents. -/
private theorem powerSeries_ext_nat_eval {S : Type*} [Field S] [CharZero S]
    (f g : PowerSeries (Polynomial S))
    (h : ∀ n : ℕ, PowerSeries.map (Polynomial.evalRingHom (n : S)) f =
      PowerSeries.map (Polynomial.evalRingHom (n : S)) g) : f = g := by
  ext1 j
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := S))).mono
  rintro _ ⟨n,rfl⟩
  exact congrArg (coeff (R := S) j) (h n)

private theorem translatedProduct_factor_coprime {S : Type*} [Field S] [CharZero S]
    (r : ℕ) (hr : r.Prime) {ζ : S} (hz : IsPrimitiveRoot ζ r)
    (i : ℕ) (a : S) (hi : ¬ r ∣ i+1) :
    translatedProduct r ζ (factor i a) = expand r hr.ne_zero (factor i a) := by
  let lhs := translatedProduct r (Polynomial.C ζ) (factor i (Polynomial.X : Polynomial S))
  let rhs := expand r hr.ne_zero (factor i (Polynomial.X : Polynomial S))
  have h : lhs = rhs := by
    apply powerSeries_ext_nat_eval
    intro n
    simp only [lhs, rhs, map_translatedProduct, map_factor, map_expand, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, factor_nat, map_pow, map_sub, map_one, expand_X]
    rw [translatedProduct_linear r hr hz _ hi, pow_mul]
  have ha := congrArg (PowerSeries.map (Polynomial.evalRingHom a)) h
  simpa only [lhs, rhs, map_translatedProduct, map_factor, map_expand, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X] using ha

/-- Exponents of the product of the r translates, in the coordinate X
before passage to the quotient coordinate X^r. -/
def normExponents (r : ℕ) (e : ℕ → R) (i : ℕ) : R :=
  r • (if r ∣ i+1 then e i else 0) +
    expandExponents r (fun j ↦ if r ∣ j+1 then 0 else e j) i

open Filter
open scoped PowerSeries.WithPiTopology Topology

private theorem continuous_expand_op {S : Type*} [CommRing S] [TopologicalSpace S] (r : ℕ)
    (hr : r ≠ 0) : Continuous (expand (R := S) r hr) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply (WithPiTopology.tendsto_iff_coeff_tendsto S _ _ _).mpr
  intro k
  simp only [coeff_expand]
  split_ifs
  · exact (WithPiTopology.continuous_coeff S _).continuousAt
  · exact tendsto_const_nhds

private theorem continuous_rescale_op {S : Type*} [CommRing S] [TopologicalSpace S] [ContinuousMul S]
    (z : S) : Continuous (rescale z) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply (WithPiTopology.tendsto_iff_coeff_tendsto S _ _ _).mpr
  intro k
  simp only [coeff_rescale]
  exact tendsto_const_nhds.mul (WithPiTopology.continuous_coeff S _).continuousAt

private theorem translatedProduct_product_field {S : Type*} [Field S] [CharZero S]
    (r : ℕ) (hr : r.Prime) {ζ : S} (hz : IsPrimitiveRoot ζ r) (e : ℕ → S) :
    translatedProduct r ζ (product e) = product (normExponents r e) := by
  let _ : TopologicalSpace S := ⊥
  let _ : DiscreteTopology S := ⟨rfl⟩
  let bad (i : ℕ) : S := if r ∣ i+1 then e i else 0
  let good (i : ℕ) : S := if r ∣ i+1 then 0 else e i
  have coord : normExponents r e = fun i ↦ r • bad i + expandExponents r good i := rfl
  rw [coord, product_add, product_nsmul, ← expand_product _ hr.ne_zero]
  have hc : Continuous (translatedProduct r ζ) := by
    simp only [continuous_iff_continuousAt, ContinuousAt, translatedProduct_apply]
    intro f
    change Tendsto (fun y ↦ translatedProduct r ζ y) _ _
    simp only [translatedProduct_apply]
    apply tendsto_finsetProd
    intro j _
    exact (continuous_rescale_op _).continuousAt
  have hl := (hasProd_factor e).map (translatedProduct r ζ) hc
  have hr' := ((hasProd_factor bad).pow r).mul
    ((hasProd_factor good).map (expand (R := S) r hr.ne_zero) (continuous_expand_op r hr.ne_zero))
  apply hl.unique
  apply hr'.congr_fun
  intro i
  by_cases hd : r ∣ i+1
  · simpa [good, bad, hd] using translatedProduct_factor_dvd r ζ hz.pow_eq_one i (e i) hd
  · simpa [good, bad, hd] using translatedProduct_factor_coprime r hr hz i (e i) hd

/-- Construct the integral normalized translated product from Euler coordinates. -/
def integralTranslatedProduct (r : ℕ) (f : PowerSeries R) : PowerSeries R :=
  product (normExponents r (exponents f))

@[simp] theorem constantCoeff_integralTranslatedProduct (r : ℕ) (f : PowerSeries R) :
    constantCoeff (integralTranslatedProduct r f) = 1 := constantCoeff_product _

/-- In any characteristic-zero coefficient field containing a primitive
r-th root, the integral translated product is exactly the product of the
r substituted series, including at the residue characteristic. -/
theorem map_integralTranslatedProduct {S : Type*} [Field S] [CharZero S]
    (ι : R →+* S) (r : ℕ) (hr : r.Prime) {ζ : S} (hz : IsPrimitiveRoot ζ r)
    (f : PowerSeries R) (hf : constantCoeff f = 1) :
    PowerSeries.map ι (integralTranslatedProduct r f) =
      translatedProduct r ζ (PowerSeries.map ι f) := by
  conv_rhs => rw [← product_exponents f hf, map_product, translatedProduct_product_field r hr hz]
  rw [integralTranslatedProduct, map_product]
  congr 1
  funext i
  simp [normExponents, expandExponents, apply_ite ι]

/-- On p-adic Euler patterns the translated product acts as BᵣUᵣ. -/
theorem pattern_integralTranslatedProduct (p r : ℕ) [Fact p.Prime] (hr : r.Prime)
    (f : PowerSeries ℤ_[p]) :
    pattern p (integralTranslatedProduct r f) = patternB r (patternU r (pattern p f)) := by
  funext n
  cases n with
  | zero => simp [pattern, patternB, patternU]
  | succ n =>
    by_cases hd : r ∣ n+1
    · have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd) hr.pos
      have hk : (n+1)/r*r = n+1 := Nat.div_mul_cancel hd
      simp only [pattern, integralTranslatedProduct, exponents_product, normExponents, expandExponents,
        patternB, patternU, hd, ↓reduceIte, map_add, nsmul_eq_mul, hk]
      generalize he : (n+1)/r = k at hpos ⊢
      cases k with
      | zero => omega
      | succ k => simp [apply_ite PadicInt.toZMod]
    · simp [pattern, integralTranslatedProduct, exponents_product, normExponents, expandExponents,
        patternB, hd]

/-- The integral norm in the quotient coordinate, with Euler coordinates Uᵣe. -/
def dividedNorm (r : ℕ) (f : PowerSeries R) : PowerSeries R :=
  product (fun i ↦ r • exponents f ((i+1)*r-1) + if r ∣ i+1 then 0 else exponents f i)

@[simp] theorem constantCoeff_dividedNorm (r : ℕ) (f : PowerSeries R) :
    constantCoeff (dividedNorm r f) = 1 := constantCoeff_product _

theorem expand_dividedNorm (r : ℕ) (hr : r ≠ 0) (f : PowerSeries R) :
    expand r hr (dividedNorm r f) = integralTranslatedProduct r f := by
  rw [dividedNorm, expand_product, integralTranslatedProduct]
  congr 1
  funext i
  by_cases h : r ∣ i+1
  · have hp := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) h) (Nat.pos_of_ne_zero hr)
    have hq := Nat.sub_add_cancel (m := 1) hp
    simp only [normExponents, expandExponents, h, ↓reduceIte, hq,
      Nat.div_mul_cancel h, Nat.add_sub_cancel]
  · simp [normExponents, expandExponents, h]

theorem pattern_dividedNorm (p r : ℕ) [Fact p.Prime] (hr : r.Prime) (f : PowerSeries ℤ_[p]) :
    pattern p (dividedNorm r f) = patternU r (pattern p f) := by
  have h := pattern_integralTranslatedProduct p r hr f
  rw [← expand_dividedNorm r hr.ne_zero, pattern_expand p r hr.ne_zero _ (constantCoeff_dividedNorm ..)] at h
  funext n
  simpa [patternB, Nat.mul_div_cancel n hr.pos] using congrFun h (n*r)

end OggCES.J0.EulerRoot
