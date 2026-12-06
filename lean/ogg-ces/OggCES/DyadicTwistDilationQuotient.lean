import OggCES.DyadicEtaDilationIdentity
import OggCES.DyadicEtaTowerOrders
import OggCES.QuadraticDirichletRestriction
import OggCES.CubicNormThreeSplit
import OggCES.DyadicOddLevelKernel

/-! # Rational dilation quotients and binary patterns of tower squares -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IntegralFourier CongruenceFourier CubicCharacter CubicDescent PadicDisc

/-- The element of the full congruence function field represented by a rational factor
and a weight-zero cubed eta product. -/
def twistedValue {N : ℕ} (np : 0 < N) (odd : Odd N) (f : Functions N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) : tower :=
  fieldEmbedding N f.toMul.val * (twistGenerator np odd c w).value

theorem twist_generator_ne_zero {N : ℕ} (np : 0 < N) (odd : Odd N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) : (twistGenerator np odd c w).value ≠ 0 := by
  intro h
  have val := twistGenerator_valuation np odd c w (⟨Complex.I, by simp⟩ : UpperHalfPlane)
  exact zero_ne_one (by simpa only [h, map_zero] using val)

theorem twisted_value_ne_zero {N : ℕ} (np : 0 < N) (odd : Odd N) (f : Functions N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) : twistedValue np odd f c w ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).mpr f.toMul.ne_zero) (twist_generator_ne_zero np odd c w)

/-- For a positive odd dilation parameter `t`, the quotient `g(z)/g(t²z)` is rational
at level `t²N`. Its Euler exponents away from `t` agree with those of `g`. -/
theorem rational_twist_dilation_quotient {t N : ℕ} (tp : 0 < t) (ot : Odd t) (np : 0 < N)
    (odd : Odd N) (f : Functions N) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    ∃ H : Functions (t^2*N), fieldEmbedding (t^2*N) H.toMul.val = twistedValue np odd f c w /
      towerMultiply (pow_pos tp 2) (twistedValue np odd f c w) ∧
      ∀ n > 0, ¬ t ∣ n → rationalFourierPattern 2 (t^2*N) H n =
        (rationalFourierPattern 2 N f + twistPattern N c) n := by
  let s := t^2
  let L := s*N
  have sp : 0 < s := pow_pos tp _
  have lev : N ∣ L := dvd_mul_left _ _
  obtain ⟨u, rep, _, pu⟩ := odd_square_eta_cube_unit (N := s) sp ot (dvd_refl s)
  let U := etaDilationUnit (dvd_refl L) u c
  let D := dilatedUnit sp (dvd_refl L) f
  let F := Forgetful.pullFunctions lev f + U - D
  let v := (twistGenerator np odd c w).value
  let V := towerMultiply sp v
  have nV : V ≠ 0 := (map_ne_zero _).mpr (twist_generator_ne_zero np odd c w)
  have hv : v = fieldEmbedding L U.toMul.val * V :=
    eta_dilation_unit_identity sp np odd (dvd_refl L) u c w rep
  have hD : fieldEmbedding L D.toMul.val = towerMultiply sp (fieldEmbedding N f.toMul.val) :=
    (multiply_degeneracy sp (dvd_refl L) f.toMul.val).symm
  refine ⟨F, ?_, ?_⟩
  · simp only [F, toMul_sub, toMul_add, Units.val_div_eq_div_val, Units.val_mul]
    change fieldEmbedding L (((Forgetful.pullFunctions lev f).toMul.val * U.toMul.val) / D.toMul.val) =
      (fieldEmbedding N f.toMul.val * v) / towerMultiply sp (fieldEmbedding N f.toMul.val * v)
    rw [map_div₀, map_mul, fieldEmbedding_pullFunctions, hD, map_mul]
    calc
      _ = (fieldEmbedding N f.toMul.val * (fieldEmbedding L U.toMul.val * V)) /
          (towerMultiply sp (fieldEmbedding N f.toMul.val) * V) := by
        rw [← mul_assoc, mul_div_mul_comm, div_self nV, mul_one]
      _ = _ := congrArg (fun z ↦ (fieldEmbedding N f.toMul.val * z) /
        (towerMultiply sp (fieldEmbedding N f.toMul.val) * V)) hv.symm
  · intro n hn away
    have hs : ¬ s ∣ n := fun h ↦ away ((dvd_pow_self t (by decide : 2 ≠ 0)).trans h)
    change rationalFourierPattern 2 L (Forgetful.pullFunctions lev f + U - D) n = _
    rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, pattern_forget,
      eta_dilation_unit_pattern_away (dvd_refl L) u c pu hn away, rational_pattern_dilated_unit,
      patternB, if_neg hs, sub_zero]
    rfl

/-- A rational function at odd level that is a square in the tower has zero binary
Euler pattern, including when the coarse open divisor has odd multiplicities. -/
theorem pattern_zero_of_odd_tower_square {N : ℕ} (np : 0 < N) (odd : Odd N)
    (f : Functions N) {x : tower} (power : x^2 = fieldEmbedding N f.toMul.val) :
    rationalFourierPattern 2 N f = 0 := by
  obtain ⟨u, k, c, h, _, zero, _, fac⟩ := quadratic_kernel_odd_level np odd f power
  simp only [fac, map_add, map_nsmul, rational_constant_pattern, zero,
    (j_minus_1728_unitPart_square _).2, nsmul_zero, zero_add]
  ext n
  simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]

/-- Lemma Z for the actual rational-factor/eta-twist presentations in section 10.
For each positive index choose an odd auxiliary parameter larger than that index. -/
theorem twisted_pattern_zero_of_square {N : ℕ} (np : 0 < N) (odd : Odd N)
    (f : Functions N) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    {k : tower} (power : k^2 = twistedValue np odd f c w) :
    rationalFourierPattern 2 N f + twistPattern N c = 0 := by
  funext n
  cases n with
  | zero => exact add_zero (0 : ZMod 2)
  | succ n =>
    let t := 2*(n+1)+1
    have tp : 0 < t := by dsimp [t]; omega
    have ot : Odd t := ⟨n+1, rfl⟩
    have away : ¬ t ∣ n+1 := fun h ↦ by
      have := Nat.le_of_dvd (Nat.succ_pos n) h
      dsimp [t] at this
      omega
    obtain ⟨H, val, pat⟩ := rational_twist_dilation_quotient tp ot np odd f c w
    have sq : (k / towerMultiply (pow_pos tp 2) k)^2 = fieldEmbedding (t^2*N) H.toMul.val := by
      rw [val, ← power, map_pow, div_pow]
    exact (pat (n+1) (Nat.succ_pos n) away).symm.trans
      (congrFun (pattern_zero_of_odd_tower_square (Nat.mul_pos (pow_pos tp 2) np) (ot.pow.mul odd) H sq) (n+1))

end OggCES.J0.DyadicCharacter

