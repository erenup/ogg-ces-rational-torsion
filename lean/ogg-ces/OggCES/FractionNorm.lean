/-
SPDX-License-Identifier: Apache-2.0
-/
import OggCES.TranslatedPolynomial
import OggCES.WeierstrassUnitPart
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The divided translation norm on meromorphic integral q-expansions

The Weierstrass polynomial descends by the integral resultant. The normalized
unit descends by its Euler coordinates. After adjoining roots of unity the
pullback is the product over all translations, including for arbitrary poles.
-/

section
noncomputable section
namespace OggCES.J0.Weierstrass

open PowerSeries
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime]

def ofNormalized (f : Series p) (hf : constantCoeff f = 1) : (Series p)ˣ :=
  (isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)).unit

@[simp] private theorem coe_ofNormalized (f : Series p) (hf : constantCoeff f = 1) :
    (ofNormalized f hf : Series p) = f := IsUnit.unit_spec _

private theorem dividedNorm_mul (r : ℕ) (f g : Series p)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    EulerRoot.dividedNorm r (f*g) = EulerRoot.dividedNorm r f * EulerRoot.dividedNorm r g := by
  rw [EulerRoot.dividedNorm, EulerRoot.exponents_mul f g hf hg, EulerRoot.dividedNorm,
    EulerRoot.dividedNorm, ← EulerRoot.product_add]
  congr 1
  funext i
  simp only [Pi.add_apply, nsmul_add]
  split_ifs <;> abel

/-- Multiplicative lower-coordinate norm on normalized unit parts. -/
def dividedUnit (r : ℕ) : (Series p)ˣ →* (Series p)ˣ where
  toFun u := ofNormalized (EulerRoot.dividedNorm r (normalize u).val) (EulerRoot.constantCoeff_dividedNorm ..)
  map_mul' u v := Units.ext (by
    simp only [map_mul, Units.val_mul, coe_ofNormalized]
    exact dividedNorm_mul r _ _ (constant_normalize _) (constant_normalize _))
  map_one' := by
    apply mul_left_cancel (a := ofNormalized (EulerRoot.dividedNorm r (normalize (1 : (Series p)ˣ)).val)
        (EulerRoot.constantCoeff_dividedNorm ..))
    apply Units.ext
    simp only [Units.val_mul, Units.val_one, mul_one, coe_ofNormalized, map_one]
    exact (dividedNorm_mul r 1 1 (by simp) (by simp)).symm.trans (by rw [mul_one])

@[simp] theorem coe_dividedUnit (r : ℕ) (u : (Series p)ˣ) :
    ((dividedUnit r u).val : Series p) = EulerRoot.dividedNorm r (normalize u).val :=
  coe_ofNormalized _ (EulerRoot.constantCoeff_dividedNorm ..)

def constantUnit (a : ℤ_[p]ˣ) : (Series p)ˣ := Units.map C.toMonoidHom a

@[simp] theorem coe_constantUnit (a : ℤ_[p]ˣ) : (constantUnit a).val = C a.val := rfl

def leadingUnit (u : (Series p)ˣ) : ℤ_[p]ˣ := Units.map constantCoeff.toMonoidHom u

private theorem normalize_const (a : ℤ_[p]ˣ) : normalize (constantUnit a) = 1 := by
  have h : leadingUnit (constantUnit a) = a := Units.ext (constantCoeff_C _)
  change constantUnit a / constantUnit (leadingUnit (constantUnit a)) = 1
  rw [h, div_self']

private theorem normalize_split (u : (Series p)ˣ) : u = constantUnit (leadingUnit u) * normalize u := by
  change u = constantUnit (leadingUnit u) * (u / constantUnit (leadingUnit u))
  rw [mul_comm, div_mul_cancel]

def scalarNorm {f : Series p} (a : Preparation f) (r : ℕ) : ℤ_[p]ˣ :=
  (((-1 : ℤ_[p]ˣ)^(r+1))^a.poly.natDegree) * (leadingUnit a.unit)^r

/-- Descended integral norm of the prepared expansion, in the lower coordinate. -/
def normSeries (f : Series p) (hf : f ≠ 0) (r : ℕ) : Series p :=
  let a := prepare f hf
  C ((p : ℤ_[p])^(a.content*r)) * ((powerRoots r a.poly : Series p) *
    ((constantUnit (scalarNorm a r) * dividedUnit r a.unit : (Series p)ˣ) : Series p))

private def normPreparation (f : Series p) (hf : f ≠ 0) (r : ℕ) (hr : 0 < r) :
    Preparation (normSeries f hf r) where
  content := (prepare f hf).content*r
  poly := powerRoots r (prepare f hf).poly
  unit := constantUnit (scalarNorm (prepare f hf) r) * dividedUnit r (prepare f hf).unit
  distinguished := distinguished_powerRoots _ ((IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top) _ hr _
    (prepare f hf).distinguished
  equation := rfl

theorem normSeries_ne (f : Series p) (hf : f ≠ 0) (r : ℕ) : normSeries f hf r ≠ 0 := by
  apply mul_ne_zero ((map_ne_zero_iff _ C_injective).mpr (pow_ne_zero _ (NeZero.ne _)))
  apply mul_ne_zero _ (Units.ne_zero _)
  exact Polynomial.coe_eq_zero_iff.not.mpr
    (monic_degree_powerRoots r _ (prepare f hf).distinguished.monic).1.ne_zero

theorem preparedUnit_norm (f : Series p) (hf : f ≠ 0) (r : ℕ) (hr : 0 < r) :
    preparedUnit _ (normSeries_ne f hf r) = dividedUnit r (preparedUnit f hf) := by
  rw [preparedUnit, (prepare _ _).unit_unique (normPreparation f hf r hr)]
  change normalize (constantUnit _ * dividedUnit r _) = _
  rw [map_mul, normalize_const, one_mul, normalize_of_constant_one _ (by simp)]
  apply Units.ext
  simp [preparedUnit, normalize_of_constant_one _ (constant_normalize _)]

private theorem map_polynomial {R S : Type*} [CommRing R] [CommRing S] (ι : R →+* S)
    (P : R[X]) : PowerSeries.map ι (P : PowerSeries R) = (P.map ι : PowerSeries S) := by
  ext n
  simp

@[simp] private theorem translated_C {R : Type*} [CommRing R] (r : ℕ) (ζ a : R) :
    EulerRoot.translatedProduct r ζ (C a) = (C a)^r := by
  simp [EulerRoot.translatedProduct_apply]

/-- Over any splitting field the expansion of this integral norm is the
actual translated product in the upstairs coordinate. -/
theorem normSeries_translation {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (ι : ℤ_[p] →+* K) (r : ℕ) (hr : r.Prime) {ζ : K} (hz : IsPrimitiveRoot ζ r)
    (f : Series p) (hf : f ≠ 0) :
    PowerSeries.map ι (expand r hr.ne_zero (normSeries f hf r)) =
      EulerRoot.translatedProduct r ζ (PowerSeries.map ι f) := by
  let a := prepare f hf
  have hu := congrArg Units.val (normalize_split a.unit)
  change (a.unit : Series p) = C ((leadingUnit a.unit : ℤ_[p]ˣ) : ℤ_[p]) * (normalize a.unit).val at hu
  conv_rhs => rw [a.equation, hu]
  simp only [map_mul, PowerSeries.map_C, map_polynomial, translated_C, translated_polynomial r hr.pos hz ι _ a.distinguished.monic]
  rw [← EulerRoot.map_integralTranslatedProduct ι r hr hz _ (constant_normalize _),
    ← EulerRoot.expand_dividedNorm r hr.ne_zero]
  change PowerSeries.map ι (expand r hr.ne_zero (C ((p : ℤ_[p])^(a.content*r)) *
    ((powerRoots r a.poly : Series p) *
      ((constantUnit (scalarNorm a r) * dividedUnit r a.unit : (Series p)ˣ) : Series p)))) = _
  simp only [Units.val_mul, coe_constantUnit, coe_dividedUnit, map_mul, expand_C, map_expand,
    PowerSeries.map_C, map_polynomial, scalarNorm, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    map_pow, map_neg, map_one, pow_mul]
  ring

/-- The norm in the quotient coordinate, for any nonzero fraction. -/
def normFrac (r : ℕ) (z : (Frac p)ˣ) : (Frac p)ˣ :=
  seriesUnit _ (normSeries_ne (num z) (num_ne z) r) /
    seriesUnit _ (normSeries_ne (den z) (den_ne z) r)

theorem unitPart_normFrac (r : ℕ) (hr : r.Prime) (z : (Frac p)ˣ) :
    unitPart (normFrac r z) = dividedUnit r (unitPart z) := by
  unfold normFrac
  rw [map_div, unitPart_seriesUnit, unitPart_seriesUnit, preparedUnit_norm _ _ _ hr.pos,
    preparedUnit_norm _ _ _ hr.pos, ← map_div]
  rfl

/-- Uᵣ is the Euler action of the translation norm for every meromorphic
expansion, even when r is the residue characteristic. -/
theorem pattern_normFrac (r : ℕ) (hr : r.Prime) (z : (Frac p)ˣ) :
    pattern p (Additive.ofMul (normFrac r z)) = patternU r (pattern p (Additive.ofMul z)) := by
  change EulerRoot.pattern p (unitPart (normFrac r z)).val = _
  rw [unitPart_normFrac r hr, coe_dividedUnit, normalize_of_constant_one _ (constant_unitPart z)]
  exact EulerRoot.pattern_dividedNorm p r hr _

/-- The meromorphic Hecke product in the local Tate coordinate. The second
argument supplies the diamond translate of the original expansion. -/
def heckeFrac (r : ℕ) (hr : r.Prime) (z diamond : (Frac p)ˣ) : (Frac p)ˣ :=
  normFrac r z * Units.map (expandFrac p r hr.ne_zero).toMonoidHom diamond

theorem pattern_heckeFrac (r : ℕ) (hr : r.Prime) (z diamond : (Frac p)ˣ) :
    pattern p (Additive.ofMul (heckeFrac r hr z diamond)) =
      patternU r (pattern p (Additive.ofMul z)) + patternB r (pattern p (Additive.ofMul diamond)) := by
  change pattern p (Additive.ofMul (normFrac r z) + Additive.ofMul
    (Units.map (expandFrac p r hr.ne_zero).toMonoidHom diamond)) = _
  rw [map_add, pattern_normFrac r hr]
  congr 1
  change EulerRoot.pattern p (unitPart (Units.map _ diamond)).val = _
  rw [unitPart_expand]
  exact EulerRoot.pattern_expand p r hr.ne_zero _ (constant_unitPart _)

section Translation

variable {K : Type*} [Field K] (ι : ℤ_[p] →+* K) (hi : Function.Injective ι)

theorem injective_rescale_nonzero (w : K) (hw : w ≠ 0) : Function.Injective (rescale w) := by
  intro a b h
  ext n
  apply mul_left_cancel₀ (pow_ne_zero n hw)
  simpa only [coeff_rescale] using congrArg (coeff n) h

/-- Embedding of meromorphic series obtained by coefficient extension followed
by the substitution X ↦ wX. -/
def translateFrac (w : K) (hw : w ≠ 0) : Frac p →+* FractionRing (PowerSeries K) :=
  IsFractionRing.lift (g := (algebraMap _ (FractionRing (PowerSeries K))).comp
    ((rescale w).comp (PowerSeries.map ι))) ((IsFractionRing.injective _ _).comp
    ((injective_rescale_nonzero w hw).comp (PowerSeries.map_injective ι hi)))

@[simp] theorem translateFrac_algebraMap (w : K) (hw : w ≠ 0) (f : Series p) :
    translateFrac ι hi w hw (algebraMap _ (Frac p) f) =
      algebraMap _ (FractionRing (PowerSeries K)) (rescale w (PowerSeries.map ι f)) :=
  IsFractionRing.lift_algebraMap _ _

/-- The actual product formula on the fraction field. After coefficient
extension, the pullback of the norm is the product over all r translations. -/
theorem normFrac_translation [CharZero K] [IsAlgClosed K] (r : ℕ) (hr : r.Prime)
    {ζ : K} (hz : IsPrimitiveRoot ζ r) (z : (Frac p)ˣ) :
    translateFrac ι hi 1 one_ne_zero (expandFrac p r hr.ne_zero (normFrac r z).val) =
      ∏ j ∈ Finset.range r, translateFrac ι hi (ζ^j) (pow_ne_zero _ (hz.isUnit hr.ne_zero).ne_zero) z.val := by
  have ratio : algebraMap _ (Frac p) (num z) / algebraMap _ (Frac p) (den z) = z.val :=
    (IsFractionRing.div_surjective (Series p) z.val).choose_spec.choose_spec.2
  have single (f : Series p) (hf : f ≠ 0) :
      translateFrac ι hi 1 one_ne_zero (expandFrac p r hr.ne_zero (seriesUnit _ (normSeries_ne f hf r)).val) =
      ∏ j ∈ Finset.range r, translateFrac ι hi (ζ^j) (pow_ne_zero _ (hz.isUnit hr.ne_zero).ne_zero)
        (algebraMap _ (Frac p) f) := by
    change translateFrac ι hi 1 one_ne_zero (expandFrac p r hr.ne_zero (algebraMap _ _ _)) = _
    simp only [expandFrac_algebraMap, translateFrac_algebraMap, rescale_one, RingHom.id_apply,
      normSeries_translation ι r hr hz f hf, EulerRoot.translatedProduct_apply, map_prod]
  change translateFrac ι hi 1 one_ne_zero (expandFrac p r hr.ne_zero
    ((seriesUnit _ (normSeries_ne (num z) (num_ne z) r)).val /
      (seriesUnit _ (normSeries_ne (den z) (den_ne z) r)).val)) = _
  rw [map_div₀, map_div₀, single, single]
  conv_rhs => rw [← ratio]
  simp [Finset.prod_div_distrib]

/-- The geometric product characterizes the norm uniquely, so its value is
independent of the chosen presentation of the input fraction. -/
theorem normFrac_eq_iff_translation [CharZero K] [IsAlgClosed K] (r : ℕ) (hr : r.Prime)
    {ζ : K} (hz : IsPrimitiveRoot ζ r) (z y : (Frac p)ˣ) :
    y = normFrac r z ↔
      translateFrac ι hi 1 one_ne_zero (expandFrac p r hr.ne_zero y.val) =
        ∏ j ∈ Finset.range r, translateFrac ι hi (ζ^j) (pow_ne_zero _ (hz.isUnit hr.ne_zero).ne_zero) z.val := by
  rw [← normFrac_translation ι hi r hr hz z]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact Units.ext ((expandFrac p r hr.ne_zero).injective
      ((translateFrac ι hi 1 one_ne_zero).injective h))

/-- Multiplicativity of the actual norm follows from its universal product
identity. -/
theorem normFrac_mul (r : ℕ) (hr : r.Prime) (z y : (Frac p)ˣ) :
    normFrac r (z*y) = normFrac r z * normFrac r y := by
  let F := FractionRing ℤ_[p]
  let K := AlgebraicClosure F
  let j := (algebraMap F K).comp (algebraMap ℤ_[p] F)
  have hj : Function.Injective j := (algebraMap F K).injective.comp (IsFractionRing.injective _ _)
  let _ : NeZero (r : F) := ⟨Nat.cast_ne_zero.mpr hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K r
  symm
  apply (normFrac_eq_iff_translation j hj r hr hζ (z*y) _).mpr
  simp only [Units.val_mul, map_mul, normFrac_translation j hj r hr hζ, Finset.prod_mul_distrib]

/-- The multiplicative translated norm on the full fraction field. -/
def fractionNorm (r : ℕ) (hr : r.Prime) : (Frac p)ˣ →* (Frac p)ˣ where
  toFun := normFrac r
  map_mul' := normFrac_mul r hr
  map_one' := by
    have h := normFrac_mul (p := p) r hr 1 1
    rw [one_mul] at h
    exact mul_left_cancel (a := normFrac r 1) (h.symm.trans (mul_one _).symm)

/-- Primitive-root geometric product formula for the two pieces of Tᵣ. -/
theorem heckeFrac_translation [CharZero K] [IsAlgClosed K] (r : ℕ) (hr : r.Prime)
    {ζ : K} (hz : IsPrimitiveRoot ζ r) (z diamond : (Frac p)ˣ) :
    translateFrac ι hi 1 one_ne_zero (expandFrac p r hr.ne_zero (heckeFrac r hr z diamond).val) =
      (∏ j ∈ Finset.range r, translateFrac ι hi (ζ^j) (pow_ne_zero _ (hz.isUnit hr.ne_zero).ne_zero) z.val) *
        translateFrac ι hi 1 one_ne_zero (expandFrac p r hr.ne_zero (expandFrac p r hr.ne_zero diamond.val)) := by
  change translateFrac ι hi 1 one_ne_zero (expandFrac p r hr.ne_zero
    ((normFrac r z).val * expandFrac p r hr.ne_zero diamond.val)) = _
  rw [map_mul, map_mul, normFrac_translation ι hi r hr hz]

end Translation

end OggCES.J0.Weierstrass
