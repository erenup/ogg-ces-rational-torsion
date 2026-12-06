import OggCES.GammaOneGeometricDilation
import OggCES.GammaOneArchimedeanOrders
import OggCES.GammaOneCubicYangUnit
import OggCES.GammaOneYangStarUnit
import OggCES.DyadicTowerSquareRoot
import Theorems.Thm_ModularCurve_order_qExpand

/-! # Fourier leading terms of the auxiliary functions in prime-level descent -/

noncomputable section
namespace OggCES.J1.Yang

open ModularCurve AlgebraicCurve CongruenceSubgroup OggCES.J1.Cuspidal OggCES.J1.Dilation
open OggCES.J0 CongruenceFourier IntegralFourier CubicCharacter PowerSeries

theorem rational_infinity_order (N : ℕ) (f : x1FunctionField N) :
    (infinityPlace N).ord (rationalFunctionHom (x1FunctionField N) f) = f.val.order := by
  rw [infinity_order]
  exact order_coeffMap (algebraMap ℚ (AlgebraicClosure ℚ)).injective f.val

/-- An unpowered Yang product with its prescribed representatives has leading
coefficient one over ℚ for every exponent vector in Yang's lattice. -/
theorem yang_leadingCoeff (N : ℕ) [NeZero N] (odd : Odd N) (m : ℕ → ℤ) (h : YangLattice N m) :
    (rationalFunction N odd m h).val.val.leadingCoeff = 1 := by
  let u := rationalFunction N odd m h
  let b := infinityOrder N m
  have ord : u.val.val.order = b := (rational_infinity_order N u.val).symm.trans
    (rationalFunction_infinityOrder odd m h)
  have base : FourierBaseChange.coefficients ℂ u.val.val = JFourier.asLaurent ℂ (fourierFraction N m) :=
    FourierBaseChange.coefficients_asLaurent ℂ _
  have eqn := congrArg (fun z : LaurentSeries ℂ ↦ z.coeff b) base
  rw [FourierBaseChange.coefficients_apply] at eqn
  have constant : (JFourier.asLaurent ℂ (fourierFraction N m)).coeff b = 1 := by
    change (classicalLaurent (specialize ℂ (RationalUnit.integralFraction b (integerUnit N m)))).coeff b = 1
    rw [RationalUnit.specialized, classicalLaurent_germ, map_one, one_mul]
    simp [PadicDisc.pack, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe,
      coeff_zero_eq_constantCoeff_apply, integerUnit_val]
  change u.val.val.leadingCoeff = 1
  rw [HahnSeries.leadingCoeff_eq, ord]
  exact_mod_cast eqn.trans constant

private theorem dilated_coordinate_exists (p : ℕ) [NeZero p] :
    ∃ J : x1FunctionField p, J.val = jqNModC ℚ p ∧
      (Fourier.towerEmbedding p J).val = towerMultiply (NeZero.pos p) jValue := by
  let hr := NeZero.pos p
  let P (N : ℕ) : Prop := ∀ [NeZero N], ∃ J : x1FunctionField N, J.val = jqNModC ℚ p ∧
    (Fourier.towerEmbedding N J).val = towerMultiply hr jValue
  have h : P (p*1) := by
    intro _
    refine ⟨dilationPull hr (rationalCoordinate 1), dilationPull_qExpand hr (rationalCoordinate 1), ?_⟩
    rw [dilationPull_tower, towerEmbedding_rationalCoordinate]
  have h' : P p := (congrArg P (Nat.mul_one p)).mp h
  exact @h' ‹NeZero p›

/-- The function j(pz) in the width-one rational Γ₁(p) field. -/
def dilatedCoordinate (p : ℕ) [NeZero p] : x1FunctionField p := (dilated_coordinate_exists p).choose

theorem dilatedCoordinate_series (p : ℕ) [NeZero p] :
    (dilatedCoordinate p).val = jqNModC ℚ p := (dilated_coordinate_exists p).choose_spec.1

theorem tower_dilatedCoordinate (p : ℕ) [NeZero p] :
    (Fourier.towerEmbedding p (dilatedCoordinate p)).val = towerMultiply (NeZero.pos p) jValue :=
  (dilated_coordinate_exists p).choose_spec.2

/-- At the rational cusp j(pz) and j(pz)−1728 have pole order p and
leading coefficient one, including both choices of the small exponent. -/
theorem dilatedCoordinate_leading_terms (p : ℕ) [NeZero p] :
    let J := dilatedCoordinate p
    J.val.order = -(p:ℤ) ∧ J.val.leadingCoeff = 1 ∧
      (J-1728).val.order = -(p:ℤ) ∧ (J-1728).val.leadingCoeff = 1 := by
  let J := (dilatedCoordinate p).val
  have ord : J.order = -(p:ℤ) := by
    change (dilatedCoordinate p).val.order = _
    rw [dilatedCoordinate_series, jqNModC, order_qExpand, order_jqModC, mul_neg_one]
  have lead : J.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, ord]
    change (dilatedCoordinate p).val.coeff _ = _
    rw [dilatedCoordinate_series, UpstreamModular.dilated_j]
    exact JFourier.leading_coeff_dilated ℚ p (NeZero.ne p)
  have nz : J ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (lead ▸ one_ne_zero)
  have c : (1728 : LaurentSeries ℚ) = HahnSeries.C (1728:ℚ) := (map_ofNat _ 1728).symm
  have nc : (1728 : LaurentSeries ℚ) ≠ 0 := by
    rw [c]
    exact (map_ne_zero _).mpr (by norm_num : (1728:ℚ) ≠ 0)
  have lt : J.orderTop < (1728 : LaurentSeries ℚ).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero nz, ← HahnSeries.order_eq_orderTop_of_ne_zero nc,
      WithTop.coe_lt_coe, c, HahnSeries.order_C, ord]
    exact neg_lt_zero.mpr (by exact_mod_cast NeZero.pos p)
  have sl := (HahnSeries.leadingCoeff_sub lt).trans lead
  have ns : J-(1728 : LaurentSeries ℚ) ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (sl ▸ one_ne_zero)
  have both := HahnSeries.orderTop_sub lt
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero ns, ← HahnSeries.order_eq_orderTop_of_ne_zero nz,
    WithTop.coe_eq_coe, ord] at both
  have shifted : (dilatedCoordinate p-1728).val = J-1728 := by
    change (x1FunctionField p).val (dilatedCoordinate p-1728) = _
    rw [map_sub, map_ofNat]
    rfl
  exact ⟨ord, lead, (congrArg HahnSeries.order shifted).trans both,
    (congrArg HahnSeries.leadingCoeff shifted).trans sl⟩

/-- The level-one quadratic and cubic radicals give the two required
numerators on dilation to Γ₁(p), with exact power identities in the tower. -/
theorem dilated_coordinate_tower_roots (p : ℕ) [NeZero p] :
    (∃ z : tower, z^2 = (Fourier.towerEmbedding p (dilatedCoordinate p-1728)).val) ∧
    (∃ z : tower, z^3 = (Fourier.towerEmbedding p (dilatedCoordinate p)).val) := by
  let hr := NeZero.pos p
  let E := (slashFixed (Gamma1 p)).subtype.comp (Fourier.towerEmbedding p)
  have square : DyadicCharacter.gammaThreeTower^2 = jValue-1728 := by
    have h := DyadicCharacter.gammaThreeTower_sq 1
    change _ = fieldEmbedding 1 (rationalJ 1 - 1728) at h
    rwa [map_sub, map_ofNat, embedding_j] at h
  constructor
  · refine ⟨towerMultiply hr DyadicCharacter.gammaThreeTower, ?_⟩
    change _ = E (dilatedCoordinate p-1728)
    rw [← map_pow, square, map_sub, map_ofNat, map_sub, map_ofNat]
    exact congrArg (·-1728) (tower_dilatedCoordinate p).symm
  · exact ⟨towerMultiply hr gammaGenerator.value, (map_pow _ _ _).symm.trans
      ((congrArg (towerMultiply hr) gammaGenerator_cube).trans (tower_dilatedCoordinate p).symm)⟩

/-- The exponent vector of u⋆ gives the exact order p−4 at infinity. -/
theorem star_infinity_order {p : ℕ} [NeZero p] (large : 5 ≤ p) (odd : Odd p) :
    (infinityPlace p).ord (rationalFunctionHom (x1FunctionField p)
      (rationalFunction p odd starExponent (star_lattice large)).val) = (p:ℤ)-4 := by
  rw [rationalFunction_infinityOrder]
  have one : 1 ∈ indices p := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have two : 2 ∈ indices p := Finset.mem_Icc.mpr ⟨by decide,by omega⟩
  have eqn := numerator_sum_eq_order odd starExponent (star_lattice large)
  have ev : ∑ g ∈ indices p, bernoulliNumerator p g * starExponent g =
      bernoulliNumerator p 1*16 + bernoulliNumerator p 2*(-4) := by
    simp [starExponent, mul_add, mul_ite, Finset.sum_add_distrib, one, two]
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (12:ℤ) ≠ 0) (Nat.cast_ne_zero.mpr (NeZero.ne p)))
  rw [← eqn, ev]
  norm_num [bernoulliNumerator]
  ring

end OggCES.J1.Yang
