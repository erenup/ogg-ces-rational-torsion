import OggCES.CubicTwistTransfer
import OggCES.CubicTwistCovariance

/-! # The cubic translation character of the product of r translates -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Matrix CongruenceSubgroup ModularGroup CongruenceFourier CubicCharacter
open scoped MatrixGroups

/-- Product of the r functions obtained by translation by sj/r. -/
def twistProduct {r : ℕ} [NeZero r] (hr : 0 < r) (s : ℤ) (x : tower) : tower :=
  ∏ j : ZMod r, fractionalShift hr (s * j.val) x

theorem divide_twistProduct {r a : ℕ} [NeZero r] (hr : 0 < r) (ha : 0 < a) (s : ℤ) (x : tower) :
    towerDivide ha (twistProduct hr s x) = twistProduct hr (a * s) (towerDivide ha x) := by
  simp only [twistProduct, map_prod, divide_shift_coordinate, mul_assoc]

theorem twistProduct_ne_zero {r : ℕ} [NeZero r] (hr : 0 < r) (s : ℤ) {x : tower} (hx : x ≠ 0) :
    twistProduct hr s x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (map_ne_zero _).mpr hx

/-- The left slash multiplier of the product of the translated radicals. -/
theorem multiplier_twistProduct {M r : ℕ} [Fact r.Prime] (away : r ≠ 3) (level : r^2 ∣ M)
    {y : tower} (ny : y ≠ 0) {χ : descentSubgroup M 3 →* MuThree} (law : Multiplier _ y χ) :
    Multiplier _ (twistProduct (Fact.out (p := r.Prime)).pos 3 y) (χ^r) := by
  classical
  let hr := (Fact.out (p := r.Prime)).pos
  intro k
  let g := k⁻¹
  obtain ⟨π, h, branch, product⟩ := multiplier_twist_branches away level ny law g
  have mem : g.val ∈ Gamma0 r := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    have dv := (dvd_pow_self r (by decide : 2 ≠ 0)).trans level
    exact (show (r : ℤ) ∣ (M : ℤ) by exact_mod_cast dv).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property.1))
  have slash (j : ZMod r) : modularSlash (h j).val y = towerScalar ((χ (h j))⁻¹) * y := by
    have e := law (h j)⁻¹
    change modularSlash (h j).val⁻¹⁻¹ y = towerScalar (χ ((h j)⁻¹)) * y at e
    simpa only [inv_inv, map_inv] using e
  let f (j : ZMod r) := fractionalShift hr (3*j.val) y
  have term (j : ZMod r) : modularSlash g.val (f j) = towerScalar ((χ (h j))⁻¹) * f (π j) := by
    change modularSlash g.val (fractionalShift hr (3*j.val) y) = _
    rw [(branch j).slash_shift hr mem, slash, map_mul, shift_scalar]
  change modularSlash g.val (∏ j, f j) = towerScalar ((χ k)^r) * ∏ j, f j
  rw [map_prod]
  simp_rw [term]
  rw [Finset.prod_mul_distrib, Equiv.prod_comp π f, ← map_prod, Finset.prod_inv_distrib, product]
  change towerScalar ((χ k⁻¹ ^ r)⁻¹) * _ = _
  rw [map_inv χ, inv_pow, inv_inv]

/-- The twist formula c_T(g^(r)) = r c_T(g), expressed on the divided coordinate.
The actual root of the translated quotient is the product of its r fractional translates. -/
theorem translation_character_twist {M r : ℕ} [Fact r.Prime] (away : r ≠ 3) (level : r^2 ∣ M)
    {x : tower} (hx : x ≠ 0) {χ : descentSubgroup M 3 →* MuThree} (character : IsTranslationCharacter M x χ) :
    IsTranslationCharacter M (twistProduct (Fact.out (p := r.Prime)).pos 3 x) (χ^r) := by
  let hr := (Fact.out (p := r.Prime)).pos
  obtain ⟨y, root, law⟩ := character
  refine ⟨twistProduct hr 3 y, ?_, multiplier_twistProduct away level (root_ne hx root) law⟩
  change (∏ j : ZMod r, fractionalShift hr (3*j.val) y)^3 =
    modularGroupAction T (∏ j : ZMod r, fractionalShift hr (3*j.val) x) /
      ∏ j : ZMod r, fractionalShift hr (3*j.val) x
  rw [← Finset.prod_pow, map_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← map_pow, root, map_div₀, shift_action_T]

end OggCES.J0.CubicDescent

