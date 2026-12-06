import OggCES.CubicTwistCharacter
import OggCES.CubicInteriorOrders
import OggCES.CubicCuspNormalization

/-! # The order at infinity of a product of fractional translates -/

namespace OggCES.J0.CubicDescent
open CongruenceFourier ModularGroup

private theorem parabolic_order (u : ℤ) (x : tower) (nx : x ≠ 0) :
    (modularSlash (T^u) x).val.order = x.val.order := by
  let y := modularSlash (T^u) x
  have ny : y.val ≠ 0 := fun e ↦ ((map_ne_zero (modularSlash (T^u))).mpr nx) (Subtype.ext e)
  have coeff (q : ℚ) : y.val.coeff q ≠ 0 ↔ x.val.coeff q ≠ 0 := by
    change (modularSlash (T^u) x).val.coeff q ≠ 0 ↔ _
    rw [modularSlash_parabolic]
    change (((integralCharacter u).val (Multiplicative.ofAdd q) : ℂ) * x.val.coeff q ≠ 0) ↔ _
    exact ⟨right_ne_zero_of_mul, fun h ↦ mul_ne_zero (Units.ne_zero _) h⟩
  exact le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero ((coeff _).mpr
      (HahnSeries.coeff_order_eq_zero.not.mpr (fun e ↦ nx (Subtype.ext e)))))
    (HahnSeries.order_le_of_coeff_ne_zero ((coeff _).mp (HahnSeries.coeff_order_eq_zero.not.mpr ny)))

theorem fractionalShift_order {r : ℕ} (hr : 0 < r) (u : ℤ) {x : tower} (nx : x ≠ 0) :
    (fractionalShift hr u x).val.order = x.val.order := by
  have e := congrArg (fun a : tower ↦ a.val.order) (divide_fractionalShift hr u x)
  change (towerDivide hr (fractionalShift hr u x)).val.order = (modularSlash (T^u) (towerDivide hr x)).val.order at e
  rw [divide_order hr _ ((map_ne_zero _).mpr nx), parabolic_order u _ ((map_ne_zero _).mpr nx),
    divide_order hr _ nx] at e
  exact (div_left_inj' (by exact_mod_cast hr.ne' : (r : ℚ) ≠ 0)).mp e

private theorem product_order {I : Type*} (f : I → tower) (nf : ∀ j, f j ≠ 0) (s : Finset I) :
    (∏ j ∈ s, f j).val.order = ∑ j ∈ s, (f j).val.order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s no ih =>
    rw [Finset.prod_insert no, Finset.sum_insert no, ← ih]
    exact HahnSeries.order_mul (fun e ↦ nf j (Subtype.ext e)) (fun e ↦
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ nf k) (Subtype.ext e))

/-- Translation preserves each order and the r factors have the same order at infinity. -/
theorem twistProduct_order {r : ℕ} [NeZero r] (hr : 0 < r) (s : ℤ) {x : tower} (nx : x ≠ 0) :
    (twistProduct hr s x).val.order = (r : ℚ) * x.val.order := by
  unfold twistProduct
  rw [product_order _ (fun _ ↦ (map_ne_zero _).mpr nx)]
  simp [fractionalShift_order hr _ nx, nsmul_eq_mul]

end OggCES.J0.CubicDescent

