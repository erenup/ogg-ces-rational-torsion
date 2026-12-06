/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalFourierCoordinates
import Definitions.Def_ModularCurve_CoeffSemilinearAut
import Definitions.Def_ModularCurve_PhiGen
import OggCES.FractionNorm

/-!
# The Hecke action on p-adic Fourier fractions

Coefficient extension identifies the translated Laurent product at a good
prime with the product defining the Weierstrass norm.
-/

noncomputable section

namespace OggCES.J0.RationalFourier

open IntegralFourier ModularCurve PowerSeries Weierstrass

local notation "Qbar" => AlgebraicClosure ℚ

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
variable (i : ℤ_[p] →+* E) (hi : Function.Injective i)

/-- Embed fractions of power series over a field in its Laurent series field. -/
def ofFraction (L : Type*) [Field L] : FractionRing (PowerSeries L) →+* LaurentSeries L :=
  IsFractionRing.lift (g := HahnSeries.ofPowerSeries ℤ L) HahnSeries.ofPowerSeries_injective

private theorem ofFraction_series (a : PowerSeries E) :
    ofFraction E (algebraMap _ _ a) = HahnSeries.ofPowerSeries ℤ E a :=
  IsFractionRing.lift_algebraMap _ _

/-- Change p-adic coefficients and take the Laurent expansion. -/
def padicLaurent : Frac p →+* LaurentSeries E :=
  (ofFraction E).comp (translateFrac i hi 1 one_ne_zero)

@[simp] theorem padicLaurent_series (a : Series p) :
    padicLaurent i hi (algebraMap _ (Frac p) a) = HahnSeries.ofPowerSeries ℤ E (a.map i) := by
  rw [padicLaurent, RingHom.comp_apply, translateFrac_algebraMap, PowerSeries.rescale_one,
    RingHom.id_apply, ofFraction_series]

private theorem twist_series (w : Eˣ) (a : PowerSeries E) :
    qTwist w (HahnSeries.ofPowerSeries ℤ E a) =
      HahnSeries.ofPowerSeries ℤ E (rescale (w : E) a) := by
  ext n
  rcases le_or_gt 0 n with pos | neg
  · lift n to ℕ using pos
    rw [qTwist_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, coeff_rescale]
    simp
  · rw [qTwist_coeff, ofPowerSeries_coeff_of_neg _ neg, ofPowerSeries_coeff_of_neg _ neg, mul_zero]

theorem laurent_translate (w : Eˣ) (a : Frac p) :
    ofFraction E (translateFrac i hi (w : E) w.ne_zero a) =
      qTwist w (padicLaurent i hi a) := by
  obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective (Series p) a
  simp only [map_div₀, translateFrac_algebraMap, ofFraction_series, padicLaurent_series, twist_series]

theorem padicLaurent_expand (r : ℕ) [NeZero r] (a : Frac p) :
    padicLaurent i hi (expandFrac p r (NeZero.ne r) a) = qExpand E r (padicLaurent i hi a) := by
  obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective (Series p) a
  simp only [map_div₀, expandFrac_algebraMap, padicLaurent_series, PowerSeries.map_expand,
    qExpand_ofPowerSeries]

private theorem coeffMap_series {L : Type*} [Field L] (ρ : L →+* E) (a : PowerSeries L) :
    coeffMap ρ (HahnSeries.ofPowerSeries ℤ L a) =
      HahnSeries.ofPowerSeries ℤ E (a.map ρ) := by
  ext n
  rcases le_or_gt 0 n with pos | neg
  · lift n to ℕ using pos
    rw [coeffMap_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, coeff_map]
  · rw [coeffMap_coeff, ofPowerSeries_coeff_of_neg _ neg, ofPowerSeries_coeff_of_neg _ neg, map_zero]

theorem padicLaurent_specialize (σ : Qbar →+* E) (a : K) :
    padicLaurent i hi (specialize ℤ_[p] a) = coeffMap σ (coeffEmb Qbar (laurent a)) := by
  obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) a
  have coeffs (v : PowerSeries ℤ) :
      (v.map (Int.castRingHom ℤ_[p])).map i =
        ((v.map (Int.castRingHom ℚ)).map (algebraMap ℚ Qbar)).map σ := by
    ext n
    simp
  simp only [map_div₀, specialize_series, padicLaurent_series, laurent_series, coeffEmb,
    coeffMap_series, coeffs]

private theorem coeffMap_qTwist {L : Type*} [Field L] (σ : L →+* E)
    (w : Lˣ) (a : LaurentSeries L) :
    coeffMap σ (qTwist w a) = qTwist (Units.map σ.toMonoidHom w) (coeffMap σ a) := by
  ext n
  rw [coeffMap_coeff, qTwist_coeff, qTwist_coeff, coeffMap_coeff, map_mul, ← map_zpow,
    Units.coe_map]
  rfl

/-- A good-prime identity of geometric Laurent expansions determines the
Weierstrass Hecke norm at each p-adic place. -/
theorem padic_hecke_of_fourier_product (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (f h : Kˣ)
    (product : ∀ ζ : Qbarˣ, IsPrimitiveRoot (ζ : Qbar) r →
      qExpand Qbar r (coeffEmb Qbar (laurent h.val)) =
        (∏ n ∈ Finset.range r, qTwist (ζ ^ n) (coeffEmb Qbar (laurent f.val))) *
          qExpand Qbar r (qExpand Qbar r (coeffEmb Qbar (laurent f.val)))) :
    Units.map (specialize ℤ_[p]).toMonoidHom h =
      heckeFrac r Fact.out (Units.map (specialize ℤ_[p]).toMonoidHom f)
        (Units.map (specialize ℤ_[p]).toMonoidHom f) := by
  let C := FractionRing ℤ_[p]
  let L := AlgebraicClosure C
  let ι := (algebraMap C L).comp (algebraMap ℤ_[p] C)
  have inj : Function.Injective ι := (algebraMap C L).injective.comp (IsFractionRing.injective _ _)
  let : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  let σ : Qbar →ₐ[ℚ] L := IsAlgClosed.lift
  have hr : r.Prime := Fact.out
  let : NeZero (r : Qbar) := ⟨Nat.cast_ne_zero.mpr hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar r
  let w := Units.mk0 ζ (hζ.ne_zero hr.ne_zero)
  let ω := Units.map σ.toRingHom.toMonoidHom w
  have prim : IsPrimitiveRoot (ω : L) r := hζ.map_of_injective (f := σ) σ.injective
  have prod := congrArg (coeffMap σ.toRingHom) (product w hζ)
  simp only [map_prod, map_mul, ModularCurve.coeffSemilinearAut.coeffMap_qExpand, coeffMap_qTwist, map_pow] at prod
  apply Units.ext
  apply (expandFrac p r hr.ne_zero).injective
  apply (translateFrac ι inj 1 one_ne_zero).injective
  rw [heckeFrac_translation ι inj r hr prim]
  apply (ofFraction L).injective
  simp only [map_mul, map_prod]
  change padicLaurent ι inj (expandFrac p r hr.ne_zero (specialize ℤ_[p] h.val)) =
    (∏ n ∈ Finset.range r, ofFraction L
      (translateFrac ι inj ((ω : L) ^ n) _ (specialize ℤ_[p] f.val))) *
        padicLaurent ι inj (expandFrac p r hr.ne_zero
          (expandFrac p r hr.ne_zero (specialize ℤ_[p] f.val)))
  have term (n : ℕ) : ofFraction L (translateFrac ι inj ((ω : L) ^ n)
      (pow_ne_zero _ ω.ne_zero) (specialize ℤ_[p] f.val)) =
      qTwist (ω ^ n) (coeffMap σ.toRingHom (coeffEmb Qbar (laurent f.val))) := by
    exact (laurent_translate ι inj (ω ^ n) _).trans
      (congrArg (qTwist (ω ^ n)) (padicLaurent_specialize ι inj σ.toRingHom f.val))
  simpa only [padicLaurent_expand, padicLaurent_specialize ι inj σ.toRingHom, term] using prod

end OggCES.J0.RationalFourier
