import OggCES.GammaOneFourierCuspPlaces

/-! # Normalized geometric orders in every Fourier chart on X₁(N) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.Fourier OggCES.J1.GoodHecke
open scoped MatrixGroups
variable (N : ℕ) [NeZero N]
local notation "F" => x1FunctionFieldBar N

private def geometricOrd (v : GeometricPlace N) : Additive Fˣ →+ ℤ where
  toFun f := v.ord f.toMul.val
  map_zero' := v.ord_one
  map_add' f h := v.ord_mul f.toMul.ne_zero h.toMul.ne_zero

private def chartOrd (g : SL(2,ℤ)) : Additive Fˣ →+ ℚ where
  toFun f := (cuspExpansion N g f.toMul.val).order
  map_zero' := by change (cuspExpansion N g 1).order = 0; rw [map_one,HahnSeries.order_one]
  map_add' f h := by
    change (cuspExpansion N g (f.toMul.val*h.toMul.val)).order = _
    rw [map_mul,HahnSeries.order_mul ((map_ne_zero _).mpr f.toMul.ne_zero) ((map_ne_zero _).mpr h.toMul.ne_zero)]

private theorem chart_nonneg (g : SL(2,ℤ)) (f : Additive Fˣ) (h : 0 ≤ geometricOrd N (fourierCuspPlace N g) f) :
    0 ≤ chartOrd N g f :=
  (mem_fourierCuspPlace N g f.toMul.val).mp
    ((fourierCuspPlace N g).mem_toValuationSubring_of_ord_nonneg_alt f.toMul.ne_zero h)

private theorem chart_zero (g : SL(2,ℤ)) (f : Additive Fˣ) (h : geometricOrd N (fourierCuspPlace N g) f = 0) :
    chartOrd N g f = 0 := by
  apply le_antisymm _ (chart_nonneg N g f h.ge)
  have hn := chart_nonneg N g (-f) (by rw [map_neg,h,neg_zero])
  simpa only [map_neg,neg_nonneg] using hn

theorem cuspExpansion_j_order (g : SL(2,ℤ)) : (cuspExpansion N g (geometricJ N)).order = -1 := by
  rw [cuspExpansion_j,← towerEmbedding_rationalCoordinate N,← geometricEmbedding_rational,
    rationalCoordinate_geometric,geometric_fourier_order,infinity_order_j]
  norm_num

/-- At the cusp g∞ the normalized order equals its pole multiplicity in the
j-map times the rational leading exponent in the Fourier chart at g. -/
theorem fourierCuspPlace_order (g : SL(2,ℤ)) (x : F) (hx : x ≠ 0) :
    ((fourierCuspPlace N g).ord x : ℚ) =
      -((fourierCuspPlace N g).ord (geometricJ N) : ℚ) * (cuspExpansion N g x).order := by
  let v := fourierCuspPlace N g
  let f : Additive Fˣ := .ofMul (Units.mk0 x hx)
  let j : Additive Fˣ := .ofMul (Units.mk0 (geometricJ N) (geometricJ_ne_zero N))
  let o := geometricOrd N v
  have zero : o (o j • f - o f • j) = 0 := by
    rw [map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id,mul_comm,sub_self]
  have hz := chart_zero N g _ zero
  rw [map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,
    show chartOrd N g j = -1 from cuspExpansion_j_order N g] at hz
  change ((o f : ℤ) : ℚ) = -((o j : ℤ) : ℚ) * chartOrd N g f
  linear_combination hz

end OggCES.J1.Cuspidal

