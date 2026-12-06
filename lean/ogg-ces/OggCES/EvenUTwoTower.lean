import OggCES.EvenUTwoExponents
import OggCES.CubicTwistFieldNorm
import OggCES.AllLevelTwistedSquareCriterion

/-! # Lemma U2 in the congruence tower, and translation squares at the prime two

For a twisted function `g` at level `2M`, `M` even, put `x(z) = g(z/2)`. Then
`x · x|T = κ² · (U₂ g)` where `U₂ g` is the field norm of the rational factor times the
eta cube with exponents `lowerTwist c`, and `κ` is a root of unity. If the binary
pattern of `g` vanishes at odd indices, `U₂ g` has zero pattern, hence is a square,
and `x|T / x` is a square in the tower (paper, Lemma roots with `r = 2`). -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Filter Function UpperHalfPlane ModularForm ModularGroup CongruenceFourier CongruenceSubgroup
  CubicCharacter CubicDescent IntegralFourier FourierDivisor PadicDisc DyadicCohomology OggCES.J0.EtaHalfShift
open scoped Topology MatrixGroups

/-- Square roots of the roots of unity `kappa δ`. -/
def kappaHalf (δ : ℕ) : ℂ :=
  if Odd δ then Complex.exp (Real.pi * Complex.I * ((δ - 1)/2 : ℕ) / 24) *
      Complex.exp (Real.pi * Complex.I / 48)
    else Complex.exp (Real.pi * Complex.I * (δ / 2 : ℕ) / 24)

theorem kappaHalf_sq (δ : ℕ) : kappaHalf δ ^ 2 = kappa δ := by
  unfold kappaHalf kappa
  split_ifs
  · rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  · rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

theorem kappaHalf_pow (δ : ℕ) : kappaHalf δ ^ 96 = 1 := by
  rw [show 96 = 2*48 from rfl, pow_mul, kappaHalf_sq, kappa_pow]

theorem kappaHalf_ne (δ : ℕ) : kappaHalf δ ≠ 0 := by
  intro h
  have := kappaHalf_pow δ
  rw [h, zero_pow (by decide)] at this
  exact zero_ne_one this

/-- The constant of the half-period identity for exponents `3c`. -/
def halfConstant (M : ℕ) (c : ℕ → ℤ) : ℂ := ∏ δ ∈ (2*M).divisors, kappaHalf δ ^ (3 * c δ)

theorem halfConstant_pow (M : ℕ) (c : ℕ → ℤ) : halfConstant M c ^ 96 = 1 := by
  unfold halfConstant
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro δ _
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, kappaHalf_pow, one_zpow]

theorem halfConstant_algebraic (M : ℕ) (c : ℕ → ℤ) : halfConstant M c ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < 96)
    (by rw [halfConstant_pow]; exact isAlgebraic_one))

def halfConst (M : ℕ) (c : ℕ → ℤ) : algebraicClosure ℚ ℂ := ⟨halfConstant M c, halfConstant_algebraic M c⟩

theorem halfConstant_ne (M : ℕ) (c : ℕ → ℤ) : halfConstant M c ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun δ _ ↦ zpow_ne_zero _ (kappaHalf_ne δ)

/-- The half-period identity for a weight-zero eta cube. -/
theorem etaTwist_half {M : ℕ} (mp : 0 < M) (two : 2 ∣ M) (c : ℕ → ℤ) (u : ℍ) :
    etaTwist (2*M) c u * etaTwist (2*M) c ((2:ℝ)⁻¹ +ᵥ u) =
      halfConstant M c ^ 2 * etaTwist M (lowerTwist c) (dilatePoint 2 two_pos u) := by
  have h := etaProduct_half mp two (fun d ↦ 3 * c d) u.im_pos
  have k : (∏ δ ∈ (2*M).divisors, kappa δ ^ (3 * c δ)) = halfConstant M c ^ 2 := by
    unfold halfConstant
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro δ _
    rw [← kappaHalf_sq, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
  rw [k] at h
  change (∏ d ∈ (2*M).divisors, eta ((d:ℂ)*(u:ℂ))^(3*c d)) *
      (∏ d ∈ (2*M).divisors, eta ((d:ℂ)*(((2:ℝ)⁻¹ +ᵥ u : ℍ) : ℂ))^(3*c d)) =
    halfConstant M c ^ 2 * ∏ d ∈ M.divisors, eta ((d:ℂ)*((dilatePoint 2 two_pos u : ℍ) : ℂ))^(3*lowerTwist c d)
  rw [coe_vadd, show ((dilatePoint 2 two_pos u : ℍ) : ℂ) = 2*(u:ℂ) from by simp [dilatePoint]]
  simp only [lowerExponent_three] at h
  convert h using 3
  · push_cast; ring_nf

theorem dividePoint_translate (w : ℍ) :
    dividePoint two_pos (T • w) = (2:ℝ)⁻¹ +ᵥ dividePoint two_pos w := by
  apply UpperHalfPlane.ext
  rw [coe_vadd]
  change ((T • w : ℍ) : ℂ) / 2 = _ + (w : ℂ) / 2
  rw [modular_T_smul, coe_vadd]
  push_cast
  ring

theorem dilate_divide (w : ℍ) : dilatePoint 2 two_pos (dividePoint two_pos w) = w := by
  apply UpperHalfPlane.ext
  change (2:ℂ) * ((w:ℂ) / 2) = w
  ring

/-- Lemma U2 for the eta part, in the congruence tower. -/
theorem divide_half_product {M : ℕ} (mp : 0 < M) (two : 2 ∣ M) (c : ℕ → ℤ)
    (w : ∑ d ∈ (2*M).divisors, c d = 0) :
    towerDivide two_pos (etaTwistGenerator (Nat.mul_pos two_pos mp) c w).value *
        modularSlash T (towerDivide two_pos (etaTwistGenerator (Nat.mul_pos two_pos mp) c w).value) =
      (constantGenerator (halfConst M c)).value^2 *
        (etaTwistGenerator mp (lowerTwist c) (lowerTwist_weight mp two w)).value := by
  let z : ℍ := ⟨Complex.I, by simp⟩
  apply (interiorGerm z).injective
  rw [towerDivide_generator, modularSlash_value, map_mul, map_mul, map_pow, interiorGerm_generator,
    interiorGerm_generator, interiorGerm_generator, interiorGerm_generator]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro q
  simp only [comp_apply, TowerGenerator.slash_f, ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
  change etaTwist (2*M) c (dividePoint two_pos (ofComplex q)) *
      etaTwist (2*M) c (dividePoint two_pos (T • ofComplex q)) =
    (halfConstant M c)^2 * etaTwist M (lowerTwist c) (ofComplex q)
  rw [dividePoint_translate, etaTwist_half mp two c, dilate_divide]

/-- Paper, Lemma roots with `r = 2`: if the binary pattern of a twisted function at a level
divisible by four vanishes at the odd indices, then for `x(z) = g(z/2)` the quotient
`x(z+1)/x(z)` is a square in the congruence tower. -/
theorem twisted_translation_square_two {M : ℕ} (mp : 0 < M) (two : 2 ∣ M) (f : Functions (2*M))
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ (2*M).divisors, c d = 0)
    (oddzero : ∀ n, ¬ 2 ∣ n → (rationalFourierPattern 2 (2*M) f + twistPattern (2*M) c) n = 0) :
    ∃ y : tower, y^2 = modularSlash T (towerDivide two_pos (etaTwistedFunction (Nat.mul_pos two_pos mp) f c w)) /
      towerDivide two_pos (etaTwistedFunction (Nat.mul_pos two_pos mp) f c w) := by
  let X := towerDivide two_pos (etaTwistedFunction (Nat.mul_pos two_pos mp) f c w)
  let y₀ := towerDivide two_pos (fieldEmbedding (2*M) f.toMul.val)
  let x := towerDivide two_pos (etaTwistGenerator (Nat.mul_pos two_pos mp) c w).value
  have hX : X = y₀ * x := by
    change towerDivide two_pos (fieldEmbedding (2*M) f.toMul.val * _) = _
    rw [map_mul]
  have nX : X ≠ 0 := (map_ne_zero _).mpr (etaTwistedFunction_ne_zero _ f c w)
  let F := ParabolicNorm.fieldNorm mp (Fact.out : Nat.Prime 2) f
  have norm : y₀ * modularSlash T y₀ = fieldEmbedding M F.toMul.val := by
    rw [CubicDescent.parabolic_norm_product (r := 2) mp two f]
    have univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [univ, Finset.prod_pair (by decide)]
    have t0 : ParabolicNorm.translated (0 : ZMod 2) = 1 := by
      simp [ParabolicNorm.translated]
    have t1 : ParabolicNorm.translated (1 : ZMod 2) = T := by
      rw [ParabolicNorm.translated, show (1 : ZMod 2).val = 1 from rfl]
      simp
    rw [t0, t1, modularSlash_one]
  have wl := lowerTwist_weight mp two w
  have prod : X * modularSlash T X =
      (constantGenerator (halfConst M c)).value^2 * etaTwistedFunction mp F (lowerTwist c) wl := by
    rw [hX, map_mul, show y₀ * x * (modularSlash T y₀ * modularSlash T x) =
      (y₀ * modularSlash T y₀) * (x * modularSlash T x) by ring, norm, divide_half_product mp two c w]
    rw [etaTwistedFunction]
    ring
  have zero : rationalFourierPattern 2 M F + twistPattern M (lowerTwist c) = 0 := by
    rw [CubicDescent.fieldNorm_pattern (r := 2) mp 2 two f, lowerTwist_pattern mp two w, ← binary_patternU_add]
    funext n
    rw [patternU, Pi.zero_apply]
    by_cases h : 2 ∣ n
    · rw [if_pos h, add_zero, show ((2:ℕ) : ZMod 2) = 0 by decide, zero_mul]
    · rw [if_neg h, oddzero n h, show ((2:ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_add]
  obtain ⟨Y, hY⟩ := etaTwisted_square_of_zero_pattern mp F (even_interior_fieldNorm mp two f inside) _ wl zero
  refine ⟨(constantGenerator (halfConst M c)).value * Y / X, ?_⟩
  change _ = modularSlash T X / X
  rw [div_pow, mul_pow, hY, ← prod]
  field_simp

end OggCES.J0.DyadicCharacter
