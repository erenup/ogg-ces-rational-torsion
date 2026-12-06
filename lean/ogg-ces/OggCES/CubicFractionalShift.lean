import OggCES.TowerMultiplyCoordinate
import OggCES.CubicDescentEtaCharacter

/-! # Fractional translations in the full congruence function field -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter ModularGroup UpperHalfPlane ModularForm Function
open scoped MatrixGroups

/-- Pullback by translation of the argument by u/r. -/
def fractionalShift {r : ℕ} (hr : 0 < r) (u : ℤ) : tower →+* tower :=
  (towerMultiply hr).comp ((modularSlash (T^u)).toRingHom.comp (towerDivide hr))

@[simp] theorem divide_fractionalShift {r : ℕ} (hr : 0 < r) (u : ℤ) (x : tower) :
    towerDivide hr (fractionalShift hr u x) = modularSlash (T^u) (towerDivide hr x) :=
  towerDivide_multiply hr _

theorem shift_scalar {r : ℕ} (hr : 0 < r) (u : ℤ) (z : MuThree) :
    fractionalShift hr u (towerScalar z) = towerScalar z := by
  apply (towerDivide hr).injective
  rw [divide_fractionalShift, divide_scalar, slash_towerScalar]

private theorem translation_dilation (r : ℕ) (v : ℤ) :
    DilationRel r (T^v) (T^((r : ℤ)*v)) := by
  simp [DilationRel, coe_T_zpow]

theorem shift_slash_translation {r : ℕ} (hr : 0 < r) (u v : ℤ) (x : tower) :
    modularSlash (T^v) (fractionalShift hr u x) = fractionalShift hr u (modularSlash (T^v) x) := by
  apply (towerDivide hr).injective
  rw [divide_slash hr (translation_dilation r v), divide_fractionalShift, divide_fractionalShift,
    divide_slash hr (translation_dilation r v), ← modularSlash_mul, ← modularSlash_mul,
    ← _root_.zpow_add, ← _root_.zpow_add, add_comm u]

theorem shift_action_T {r : ℕ} (hr : 0 < r) (u : ℤ) (x : tower) :
    modularGroupAction T (fractionalShift hr u x) = fractionalShift hr u (modularGroupAction T x) := by
  change modularSlash T⁻¹ (fractionalShift hr u x) = fractionalShift hr u (modularSlash T⁻¹ x)
  simpa only [_root_.zpow_neg_one] using shift_slash_translation hr u (-1) x

private def shiftGenerator {r : ℕ} (hr : 0 < r) (u : ℤ) (i : TowerGenerator) :=
  (((i.divide hr).slash (T^u)).multiply hr)

private theorem shift_generator {r : ℕ} (hr : 0 < r) (u : ℤ) (i : TowerGenerator) :
    fractionalShift hr u i.value = (shiftGenerator hr u i).value := by
  change towerMultiply hr (modularSlash (T^u) (towerDivide hr i.value)) = _
  rw [towerDivide_generator, modularSlash_value, towerMultiply_generator]
  rfl

private def shiftPoint {r : ℕ} (hr : 0 < r) (u : ℤ) (z : ℍ) :=
  dividePoint hr (T^u • dilatePoint r hr z)

private theorem coe_shiftPoint {r : ℕ} (hr : 0 < r) (u : ℤ) (z : ℍ) :
    (shiftPoint hr u z : ℂ) = (z : ℂ) + u/r := by
  change ((T ^ u • dilatePoint r hr z : ℍ) : ℂ) / r = _
  rw [coe_T_zpow_smul_eq]
  change ((r : ℂ) * z + u) / r = _
  field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne']

private theorem shift_function {r : ℕ} (hr : 0 < r) (u : ℤ) (i : TowerGenerator) :
    (shiftGenerator hr u i).f = i.f ∘ shiftPoint hr u := by
  rw [shiftGenerator, TowerGenerator.multiply_function]
  funext z
  simp [TowerGenerator.slash_f, Function.comp_apply, SL_slash_apply, shiftPoint, TowerGenerator.divide]

/-- Changing the coordinate to z/s multiplies the numerator of the translation by s. -/
theorem divide_shift_coordinate {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (u : ℤ) (x : tower) :
    towerDivide hs (fractionalShift hr u x) = fractionalShift hr ((s : ℤ)*u) (towerDivide hs x) := by
  obtain ⟨i, rfl⟩ := TowerGenerator.value_surjective x
  rw [shift_generator, towerDivide_generator, towerDivide_generator, shift_generator]
  apply TowerGenerator.value_eq_of_function_eq
  change (shiftGenerator hr u i).f ∘ dividePoint hs = _
  rw [shift_function, shift_function]
  funext z
  apply congrArg i.f
  apply UpperHalfPlane.ext
  change (shiftPoint hr u (dividePoint hs z) : ℂ) = (shiftPoint hr ((s : ℤ)*u) z : ℂ) / s
  rw [coe_shiftPoint, coe_shiftPoint]
  change (z : ℂ)/s + (u : ℂ)/r = ((z : ℂ) + ((s : ℤ)*u : ℤ)/r)/s
  push_cast
  field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne', show (s : ℂ) ≠ 0 by exact_mod_cast hs.ne']

end OggCES.J0.CubicDescent

