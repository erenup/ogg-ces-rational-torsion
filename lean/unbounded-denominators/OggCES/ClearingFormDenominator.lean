module

public import OggCES.DiscDenominator
public import OggCES.RootDenominators

/-! # The local clearing polynomial and the actual modular form -/

@[expose] public section
noncomputable section

namespace OggCES.J0.PoleClearing

open PowerSeries IntegralFourier
open scoped Polynomial

/-- The same integral factor relates both weight-twelve Fourier series to the
numerator and denominator of the Tate j-coordinate. -/
theorem exists_common_discriminant_factor :
    ∃ T : PowerSeries ℤ, e4^3 - e6^2 = X*T ∧
      (1728 : ℤ) • e4^3 = JFourier.unitSeries*T := by
  have e₄ : constantCoeff e4 = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [e4]
  have e₆ : constantCoeff e6 = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [e6]
  obtain ⟨T, hT⟩ := X_dvd_iff.mpr
    (show constantCoeff (e4^3 - e6^2) = 0 by simp [e₄, e₆])
  have relation : JFourier.unitSeries * (e4^3-e6^2) = X * ((1728 : ℤ) • e4^3) := by
    apply map_injective (Int.castRingHom ℂ) Int.cast_injective
    simp only [map_mul, map_sub, map_pow, map_X, map_zsmul,
      ← qExpansion_e4, ← qExpansion_e6]
    rw [JFourier.series_relation, zsmul_eq_mul]
    push_cast
    ring
  refine ⟨T, hT, mul_left_cancel₀ X_ne_zero ?_⟩
  rw [← relation, hT]
  ring

/-- One integral factor works in every degree, including degree zero. -/
theorem integralClearingForm_factorization :
    ∃ T : PowerSeries ℤ, ∀ P : ℤ[X], integralClearingForm P =
      PadicDisc.clearedJSeries P * T^P.natDegree := by
  obtain ⟨T, hB, hA⟩ := exists_common_discriminant_factor
  refine ⟨T, fun P ↦ ?_⟩
  rw [integralClearingForm, PadicDisc.clearedJSeries, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have degree : i.val + (P.natDegree-i.val) = P.natDegree := by omega
  have powers := pow_add T i.val (P.natDegree-i.val)
  rw [degree] at powers
  have cast (a : ℤ) : PowerSeries.C a = (a : PowerSeries ℤ) := by
    simpa only [Int.cast_id] using map_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ) a
  rw [hA, hB, mul_pow, mul_pow, powers, zsmul_eq_mul, cast]
  ring

theorem clearedJSeries_dvd_integralClearingForm (P : ℤ[X]) :
    PadicDisc.clearedJSeries P ∣ integralClearingForm P := by
  obtain ⟨T,hT⟩ := integralClearingForm_factorization
  exact ⟨T^P.natDegree,hT P⟩

/-- A pair of local denominators of the chosen polynomial are cleared by the
Fourier expansion of its modular form and the expansion translated by ζ. -/
theorem clear_translated_root {R K : Type*} [CommRing R] [Field K] [CharZero K]
    (ι : R →+* K) {n : ℕ} (hn : 0 < n) (S : PowerSeries K)
    (A B H : PowerSeries R) (ζ : R) (P : ℤ[X])
    (hs : constantCoeff S = 1) (hh : constantCoeff H = 1)
    (ha : ι (constantCoeff A) ≠ 0) (hb : ι (constantCoeff B) ≠ 0)
    (power : S^n * (map ι (rescale ζ B * A))^n = (map ι ((rescale ζ A * B)*H))^n)
    (hA : A ∣ map (Int.castRingHom R) (PadicDisc.clearedJSeries P))
    (hB : B ∣ map (Int.castRingHom R) (PadicDisc.clearedJSeries P)) :
    let F := map (Int.castRingHom R) (integralClearingForm P)
    ∃ W : PowerSeries R, map ι W = map ι (F * rescale ζ F) * S := by
  have d := map_dvd (map (Int.castRingHom R)) (clearedJSeries_dvd_integralClearingForm P)
  exact RootDenominators.clear_translated_root ι hn S A B H _ ζ hs hh ha hb power
    (hA.trans d) (hB.trans d)

end OggCES.J0.PoleClearing
