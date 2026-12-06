import OggCES.CubicRationalTwist
import OggCES.CubicInteriorOrders

/-! # Interior orders of the rational twist norm and its branches -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier UpperHalfPlane ModularGroup WithZero

/-- The valuation of a fractionally translated function is the valuation at the
corresponding translated point of the upper half-plane. -/
theorem valuation_fractional_shift {r : ℕ} (hr : 0 < r) (u : ℤ) (x : tower) (z : ℍ) :
    towerValuation z (fractionalShift hr u x) =
      towerValuation (dividePoint hr ((T^u) • dilatePoint r hr z)) x := by
  rw [← towerValuation_divide hr x,← towerValuation_slash (towerDivide hr x) (T^u) (dilatePoint r hr z),← divide_fractionalShift,
    towerValuation_divide,divide_dilatePoint]

/-- The interior order of the j-th branch of the twist. -/
def branchOrder {r N : ℕ} (hr : 0 < r) (z : ℍ) (f : Functions N) (j : ZMod r) : ℤ :=
  -log (towerValuation z (fractionalShift hr j.val (fieldEmbedding N f.toMul.val)))

theorem branch_order_multiple {r N n : ℕ} (hr : 0 < r) (z : ℍ) (f : Functions N)
    (inside : InteriorMultiple n f) (j : ZMod r) : (n:ℤ) ∣ branchOrder hr z f j := by
  unfold branchOrder
  rw [valuation_fractional_shift]
  apply inside

theorem branch_order_zero {r N : ℕ} [NeZero r] (hr : 0 < r) (z : ℍ) (f : Functions N) :
    branchOrder (r:=r) hr z f 0 = -log (towerValuation z (fieldEmbedding N f.toMul.val)) := by
  simp [branchOrder,valuation_fractional_shift]

private theorem order_product {ι : Type*} (s : Finset ι) (z : ℍ) (a : ι → tower) (nz : ∀ i, a i ≠ 0) :
    -log (towerValuation z (∏ i ∈ s, a i)) = ∑ i ∈ s, -log (towerValuation z (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,map_mul,
      log_mul ((map_ne_zero _).mpr (nz i)) ((map_ne_zero _).mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ nz j)),
      neg_add,ih]

/-- The order of the rational norm at z is the sum of the ordinary branch orders. -/
theorem norm_twist_order {r M : ℕ} [Fact r.Prime] (mp : 0 < M) (bad : r ∣ M)
    (f : Functions (r*M)) (z : ℍ) :
    -log (towerValuation z (fieldEmbedding (r*M) (normTwist mp Fact.out f).toMul.val)) =
      ∑ j : ZMod r, branchOrder (Fact.out : r.Prime).pos z f j := by
  rw [normTwist_product mp bad]
  simp only [twistProduct,one_mul,branchOrder]
  exact order_product Finset.univ z _ (fun _ ↦ (map_ne_zero _).mpr ((map_ne_zero _).mpr f.toMul.ne_zero))

theorem norm_twist_interior {r M n : ℕ} [Fact r.Prime] (mp : 0 < M) (bad : r ∣ M)
    (f : Functions (r*M)) (inside : InteriorMultiple n f) : InteriorMultiple n (normTwist mp Fact.out f) := by
  intro z
  rw [norm_twist_order mp bad]
  exact Finset.dvd_sum (fun j _ ↦ branch_order_multiple _ z f inside j)

/-- Taking a quotient subtracts the two interior orders even when either has a pole. -/
theorem interior_order_sub {N : ℕ} (f g : Functions N) (z : ℍ) :
    -log (towerValuation z (fieldEmbedding N (f-g).toMul.val)) =
      -log (towerValuation z (fieldEmbedding N f.toMul.val)) - -log (towerValuation z (fieldEmbedding N g.toMul.val)) := by
  rw [show (f-g).toMul.val = f.toMul.val/g.toMul.val by simp [toMul_sub],map_div₀,map_div₀,
    log_div ((map_ne_zero _).mpr ((map_ne_zero _).mpr f.toMul.ne_zero))
      ((map_ne_zero _).mpr ((map_ne_zero _).mpr g.toMul.ne_zero))]
  abel

end OggCES.J0.CubicDescent

