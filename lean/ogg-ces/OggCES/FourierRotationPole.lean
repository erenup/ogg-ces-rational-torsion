import OggCES.FourierNormComparison

/-! The simple pole of j separates a rotational branch from a dilation of
degree greater than one over any coefficient field. -/

section
noncomputable section

namespace OggCES.J0.BadHecke

open Function PowerSeries Weierstrass

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] (ι : ℤ_[p] →+* E) (hi : Injective ι)

theorem rotation_j_ne_dilated {a : E} (ha : a ≠ 0) (d : ℕ) (hd : 1 < d) :
    rotation ι hi a ha IntegralFourier.j ≠
      rotation ι hi 1 one_ne_zero (IntegralFourier.substitute d (by omega) IntegralFourier.j) := by
  let T := FractionRing (PowerSeries E)
  let l := algebraMap (PowerSeries E) T
  let H := PowerSeries.map ι (PowerSeries.map (Int.castRingHom ℤ_[p]) JFourier.unitSeries)
  let U := PowerSeries.map ι (PowerSeries.map (Int.castRingHom ℤ_[p]) (expand d (by omega) JFourier.unitSeries))
  have left : rotation ι hi a ha IntegralFourier.j = l (rescale a H) / l (C a * X) := by
    rw [JFourier.integral_fraction]
    simp only [rotation,RingHom.comp_apply,map_div₀,IntegralFourier.specialize_series,
      translateFrac_algebraMap,map_X,rescale_X]
    rfl
  have right : rotation ι hi 1 one_ne_zero (IntegralFourier.substitute d (by omega) IntegralFourier.j) =
      l U / l (X^d) := by
    rw [JFourier.dilated_fraction]
    simp only [rotation,RingHom.comp_apply,map_div₀,IntegralFourier.specialize_series,
      translateFrac_algebraMap,rescale_one,RingHom.id_apply,map_pow,map_X]
    rfl
  have nz₁ : l (C a * X) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mul_ne_zero ((map_ne_zero_iff _ C_injective).mpr ha) X_ne_zero)
  have nz₂ : l (X^d) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero _ X_ne_zero)
  intro e
  rw [left,right] at e
  have cross : (rescale a H) * X^d = U * (C a * X) :=
    (IsFractionRing.injective _ T) (by simpa only [map_mul] using (div_eq_div_iff nz₁ nz₂).mp e)
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [ek,pow_succ,← mul_assoc,← mul_assoc] at cross
  have c := congrArg constantCoeff (mul_right_cancel₀ (X_ne_zero (R:=E)) cross)
  have hk : k ≠ 0 := by omega
  have hu : constantCoeff U = 1  := by
    simp only [U,← coeff_zero_eq_constantCoeff_apply,coeff_map]
    rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_expand,JFourier.unitSeries_constant,map_one,map_one]
  apply ha
  simpa only [map_mul,map_pow,constantCoeff_X,zero_pow hk,mul_zero,hu,one_mul,constantCoeff_C] using c.symm

end OggCES.J0.BadHecke
