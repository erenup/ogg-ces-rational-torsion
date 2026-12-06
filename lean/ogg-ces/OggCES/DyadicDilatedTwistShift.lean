import OggCES.DyadicTwistedDilation
import OggCES.DyadicCohomologyCoefficients

/-! # The fractional translation of a square-dilated eta twist -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Function UpperHalfPlane ModularGroup CongruenceSubgroup CongruenceFourier DyadicCharacter ModularForm
open scoped MatrixGroups

/-- Translation by `1/r` acts on `v(r²z)` by translating the original argument by `r`. -/
theorem shift_square_dilation {r : ℕ} (hp : 0 < r) (v : tower) :
    rationalShift hp (towerMultiply (pow_pos hp 2) v) =
      towerMultiply (pow_pos hp 2) (modularSlash (T^(r : ℤ)) v) := by
  obtain ⟨i, rfl⟩ := TowerGenerator.value_surjective v
  rw [towerMultiply_generator, rationalShift_generator, modularSlash_value, towerMultiply_generator]
  apply TowerGenerator.value_eq_of_function_eq
  funext z
  change (i.multiply (pow_pos hp 2)).f ((r : ℝ)⁻¹ +ᵥ z) = _
  rw [TowerGenerator.multiply_function, TowerGenerator.multiply_function]
  simp only [comp_apply, TowerGenerator.slash_f, SL_slash_apply, neg_zero, zpow_zero, mul_one]
  apply congrArg i.f
  apply UpperHalfPlane.ext
  rw [coe_T_zpow_smul_eq]
  change ((r^2 : ℕ) : ℂ) * (((r : ℝ)⁻¹ +ᵥ z : ℍ) : ℂ) =
    ((r^2 : ℕ) : ℂ) * z + (r : ℤ)
  rw [coe_vadd]
  push_cast
  field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hp.ne']
  ring

theorem multiply_tower_mu {d : ℕ} (dp : 0 < d) (c : Mu) :
    towerMultiply dp (towerMu c).val = (towerMu c).val := by
  have h : towerDivide dp (towerMu c).val = (towerMu c).val := by
    apply Subtype.ext
    change divideHahn dp (towerMu c).val.val = (towerMu c).val.val
    rw [towerMu_expansion]
    exact HahnSeries.embDomainRingHom_C ..
  exact (congrArg (towerMultiply dp) h).symm.trans (towerMultiply_divide dp _)

/-- The translation multiplier of the dilated twist has a square root among the constant
dyadic roots of unity in the arithmetic tower. -/
theorem dilated_twist_shift_square {r N : ℕ} (rp : 0 < r) (np : 0 < N) (odd : Odd N)
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    let v := towerMultiply (pow_pos rp 2) (twistGenerator np odd c w).value
    ∃ b : Mu, rationalShift rp v = (towerMu b).val^2 * v := by
  let g : Gamma0 N := (levelTranslation N)^(r : ℤ)
  let a : Mu := ⟨twistCharacter N c g, 2, twistCharacter_four c g⟩
  obtain ⟨b, hb⟩ := mu_has_roots a 2 (by decide)
  have hc : (constantGenerator (twistScalar c g)).value = (towerMu a).val :=
    Subtype.ext ((constantGenerator_val _).trans (towerMu_expansion a).symm)
  have hpow : (towerMu b).val^2 = (towerMu a).val := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hb]
  have h := twistGenerator_slash np odd c w g
  change modularSlash (T^(r : ℤ)) _ = _ at h
  dsimp only
  refine ⟨b, ?_⟩
  rw [shift_square_dilation, h, hc, map_mul, multiply_tower_mu, hpow]

end OggCES.J0.DyadicCohomology

