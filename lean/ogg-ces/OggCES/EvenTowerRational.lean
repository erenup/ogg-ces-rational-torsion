import OggCES.EvenTwistDepletion

/-! # Rational coefficients and the translation `T`

The slash by `T^a` multiplies the coefficient of `q^e` by `exp(2πiae)`. If a tower element
with rational coefficients is invariant under `T²`, its exponents lie in `½ℤ`, so `T`
multiplies its coefficients by `±1` and preserves rationality. If moreover `y · y|T` is a
constant, the order of `y` is `0` and the constant is the square of the rational constant
term. These facts replace the Galois steps of the paper's Lemma idx2. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier ModularGroup HahnSeries
open scoped MatrixGroups

/-- Rational Fourier coefficients. -/
def RationalTower (y : tower) : Prop := ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ y.val = y.val

theorem RationalTower.mul {x y : tower} (hx : RationalTower x) (hy : RationalTower y) : RationalTower (x*y) := by
  intro σ
  change coefficientEquiv σ (x.val * y.val) = x.val * y.val
  rw [map_mul, hx σ, hy σ]

theorem RationalTower.inv {x : tower} (hx : RationalTower x) : RationalTower x⁻¹ := by
  intro σ
  change coefficientEquiv σ (x.val)⁻¹ = (x.val)⁻¹
  rw [map_inv₀, hx σ]

theorem RationalTower.div {x y : tower} (hx : RationalTower x) (hy : RationalTower y) : RationalTower (x/y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

theorem RationalTower.pow {x : tower} (hx : RationalTower x) (n : ℕ) : RationalTower (x^n) := by
  intro σ
  change coefficientEquiv σ (x.val^n) = x.val^n
  rw [map_pow, hx σ]

theorem RationalTower.one : RationalTower 1 := fun σ ↦ by
  change coefficientEquiv σ 1 = 1
  exact map_one _

theorem RationalTower.add {x y : tower} (hx : RationalTower x) (hy : RationalTower y) : RationalTower (x+y) := by
  intro σ
  change coefficientEquiv σ (x.val + y.val) = x.val + y.val
  rw [map_add, hx σ, hy σ]

theorem coefficientEquiv_coeff (σ : ℂ ≃+* ℂ) (x : PuiseuxAmbient) (e : ℚ) :
    (coefficientEquiv σ x).coeff e = σ (x.coeff e) := rfl

theorem slashT_val (a : ℤ) (y : tower) :
    (modularSlash (T^a) y).val = twist (translationCharacter^a) y.val := by
  rw [modularSlash_parabolic]
  rfl

theorem slashT_coeff (a : ℤ) (y : tower) (e : ℚ) :
    (modularSlash (T^a) y).val.coeff e = ((translationCharacter (Multiplicative.ofAdd e))^a : ℂˣ) * y.val.coeff e := by
  rw [slashT_val, twist_coeff, MonoidHom.zpow_apply]

theorem slashT_one (y : tower) : modularSlash T y = modularSlash (T^(1:ℤ)) y := by rw [zpow_one]

/-- `T` preserves rationality of `T²`-invariant elements. -/
theorem rational_slash_T {y : tower} (hy : RationalTower y) (h2 : modularSlash (T^(2:ℤ)) y = y) :
    RationalTower (modularSlash T y) := by
  intro σ
  rw [slashT_one]
  ext e
  rw [coefficientEquiv_coeff, slashT_coeff, zpow_one]
  have c2 : (modularSlash (T^(2:ℤ)) y).val.coeff e = y.val.coeff e := by rw [h2]
  rw [slashT_coeff] at c2
  have ce := congrArg (fun x : PuiseuxAmbient ↦ x.coeff e) (hy σ)
  simp only [coefficientEquiv_coeff] at ce
  by_cases z : y.val.coeff e = 0
  · rw [z, mul_zero, map_zero]
  · have sq : ((translationCharacter (Multiplicative.ofAdd e) : ℂˣ) : ℂ)^2 = 1 := by
      have := mul_right_cancel₀ z (c2.trans (one_mul _).symm)
      simpa [Units.val_zpow_eq_zpow_val] using this
    rw [map_mul, ce]
    congr 1
    have hpm := mul_self_eq_one_iff.mp (show ((translationCharacter (Multiplicative.ofAdd e) : ℂˣ) : ℂ) *
      ((translationCharacter (Multiplicative.ofAdd e) : ℂˣ) : ℂ) = 1 by rw [← pow_two]; exact sq)
    rcases hpm with h | h <;> rw [h] <;> simp


theorem twist_ne_zero (χ : Character) {x : PuiseuxAmbient} (hx : x ≠ 0) : twist χ x ≠ 0 := by
  intro h
  apply hx
  ext a
  have := congrArg (fun y : PuiseuxAmbient ↦ y.coeff a) h
  simp only [twist_coeff, HahnSeries.coeff_zero, mul_eq_zero, Units.ne_zero, false_or] at this
  simpa using this

theorem order_twist (χ : Character) (x : PuiseuxAmbient) : (twist χ x).order = x.order := by
  by_cases hx : x = 0
  · subst hx
    have : twist χ 0 = 0 := by ext a; simp
    rw [this]
  · have ht := twist_ne_zero χ hx
    apply le_antisymm
    · apply order_le_of_coeff_ne_zero
      rw [twist_coeff]
      exact mul_ne_zero (χ _).ne_zero (coeff_order_eq_zero.not.mpr hx)
    · apply order_le_of_coeff_ne_zero
      have := coeff_order_eq_zero.not.mpr ht
      rw [twist_coeff] at this
      exact right_ne_zero_of_mul this

theorem leadingCoeff_twist (χ : Character) (x : PuiseuxAmbient) :
    (twist χ x).leadingCoeff = (χ (Multiplicative.ofAdd x.order) : ℂ) * x.leadingCoeff := by
  rw [leadingCoeff_eq, leadingCoeff_eq, order_twist, twist_coeff]

/-- If `y · y|T` is a nonzero constant `c` and `y` is rational and `T²`-invariant, then the
order of `y` is zero and `c` is the square of its rational constant term. -/
theorem norm_constant_square {y : tower} (hy : RationalTower y) (ny : y ≠ 0) {c : ℂ}
    (hc : (y * modularSlash T y).val = HahnSeries.C c) :
    c = (y.val.coeff 0)^2 ∧ y.val.coeff 0 ≠ 0 ∧ ∀ σ : ℂ ≃+* ℂ, σ (y.val.coeff 0) = y.val.coeff 0 := by
  have hv : (modularSlash T y).val = twist translationCharacter y.val := by
    rw [slashT_one, slashT_val]
    congr 1
    exact zpow_one translationCharacter
  have nx : y.val ≠ 0 := fun h ↦ ny (Subtype.ext h)
  have prod : y.val * twist translationCharacter y.val = HahnSeries.C c := by
    rw [← hv]; exact hc
  have lx : y.val.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr nx
  have lv : (twist translationCharacter y.val).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (twist_ne_zero _ nx)
  have ord := order_mul_of_ne_zero (mul_ne_zero lx lv)
  rw [prod, order_C, order_twist] at ord
  have o0 : y.val.order = 0 := by linarith
  have lc := leadingCoeff_mul y.val (twist translationCharacter y.val)
  rw [prod, leadingCoeff_twist, o0] at lc
  have χ0 : (translationCharacter (Multiplicative.ofAdd (0:ℚ)) : ℂ) = 1 := by
    rw [ofAdd_zero, map_one, Units.val_one]
  have lcC : (HahnSeries.C c : PuiseuxAmbient).leadingCoeff = c := by
    rw [leadingCoeff_eq, order_C]; simp
  rw [lcC, χ0, one_mul] at lc
  have e0 : y.val.leadingCoeff = y.val.coeff 0 := by rw [leadingCoeff_eq, o0]
  rw [e0] at lc lx
  refine ⟨by rw [lc]; ring, lx, fun σ ↦ ?_⟩
  have := congrArg (fun x : PuiseuxAmbient ↦ x.coeff 0) (hy σ)
  simpa only [coefficientEquiv_coeff] using this

end OggCES.J0.DyadicCharacter
