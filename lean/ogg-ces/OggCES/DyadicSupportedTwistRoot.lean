import OggCES.DyadicEtaDilationIdentity
import OggCES.DyadicDilatedTwistShift
import OggCES.QuadraticDirichletRestriction
import OggCES.DyadicEllipticInterior
import OggCES.CubicNormThreeSplit
import OggCES.DyadicTowerMultiplier

/-! # The square root of the fractional translation quotient in Lemma D2 -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open CubicCharacter CubicDescent DyadicCharacter CongruenceFourier CongruenceSubgroup
  IntegralFourier FourierDivisor PadicDisc LargePrime

/-- Integer CDT applied to a rational eta correction supplies the translation square root
for the paper's twisted function with even interior orders at every positive odd level. -/
theorem supported_twist_translation_square {r N : ℕ} (rp : 0 < r) (orr : Odd r)
    (np : 0 < N) (odd : Odd N) (f : Functions N) (inside : InteriorMultiple 2 f)
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (support : ∀ n > 0, ¬ r ∣ n → rationalFourierPattern 2 N f n + twistPattern N c n = 0) :
    let a := fieldEmbedding N f.toMul.val * (twistGenerator np odd c w).value
    ∃ y : tower, y^2 = rationalShift rp a / a := by
  let s := r^2
  let L := 4*(s*N)
  have sp : 0 < s := pow_pos rp _
  have lp : 0 < L := Nat.mul_pos (by decide) (Nat.mul_pos sp np)
  have level : s*N ∣ L := dvd_mul_left _ _
  have lev : N ∣ L := (dvd_mul_left N s).trans level
  obtain ⟨u, rep, du, pu⟩ := odd_square_eta_cube_unit (N := s) sp orr (dvd_refl s)
  let U := etaDilationUnit level u c
  let F := Forgetful.pullFunctions lev f + U
  let v := (twistGenerator np odd c w).value
  let V := towerMultiply sp v
  have dU : openDivisor lp.ne' U = 0 := eta_dilation_unit_divisor sp lp level u c du
  have dF : Allowed (openDivisor lp.ne') 2 F := by
    have h : InteriorMultiple 2 (Forgetful.pullFunctions lev f) := by
      intro z
      simpa only [fieldEmbedding_pullFunctions] using inside z
    obtain ⟨D, hD⟩ := (open_iff_even_interior lp (no_root_neg_one_of_four (dvd_mul_right 4 _)) _).mpr h
    exact ⟨D, by simpa only [F, map_add, dU, add_zero] using hD⟩
  have pF (n : ℕ) (hn : 0 < n) (away : ¬ r ∣ n) : rationalFourierPattern 2 L F n = 0 := by
    rw [show F = Forgetful.pullFunctions lev f + U from rfl, map_add, Pi.add_apply, pattern_forget,
      eta_dilation_unit_pattern_away level u c pu hn away]
    exact support n hn away
  obtain ⟨y, hy⟩ := translated_tower_root_of_integerCDT CDT.WeakFields.integerCDT lp rp F.toMul.val
    (fun e ↦ F.toMul.ne_zero (Subtype.ext e)) ((openDivisor_multiple_iff lp.ne' F 2).mp dF) pF
  let x := fieldEmbedding L F.toMul.val
  change y^2 = rationalShift rp x / x at hy
  have hx : x = fieldEmbedding N f.toMul.val * fieldEmbedding L U.toMul.val := by
    change fieldEmbedding L ((Forgetful.pullFunctions lev f).toMul.val * U.toMul.val) = _
    rw [map_mul, fieldEmbedding_pullFunctions]
  have fac : fieldEmbedding N f.toMul.val * v = x * V := by
    calc
      _ = fieldEmbedding N f.toMul.val * (fieldEmbedding L U.toMul.val * V) :=
        congrArg _ (eta_dilation_unit_identity sp np odd level u c w rep)
      _ = x * V := by rw [hx, mul_assoc]
  have nv : v ≠ 0 := by
    intro h
    have val := twistGenerator_valuation np odd c w (⟨Complex.I, by simp⟩ : UpperHalfPlane)
    exact zero_ne_one (by simpa only [show (twistGenerator np odd c w).value = 0 from h, map_zero] using val)
  have nV : V ≠ 0 := (map_ne_zero _).mpr nv
  obtain ⟨b, hb⟩ := dilated_twist_shift_square rp np odd c w
  change rationalShift rp V = (towerMu b).val^2 * V at hb
  refine ⟨y*(towerMu b).val, ?_⟩
  change _ = rationalShift rp (fieldEmbedding N f.toMul.val * v) / (fieldEmbedding N f.toMul.val * v)
  rw [mul_pow, hy, fac, map_mul, hb, mul_div_mul_comm, mul_div_cancel_right₀ _ nV]

/-- The geometric descent factorization now follows directly from the order and Euler-pattern
conditions of D2. -/
theorem eta_twist_dilation_of_support {r M : ℕ} [hp : Fact r.Prime] (orr : Odd r)
    (mp : 0 < M) (odd : Odd M) (cop : r.Coprime M) (f : Functions (r*M))
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ (r*M).divisors, c d = 0)
    (support : ∀ n > 0, ¬ r ∣ n → rationalFourierPattern 2 (r*M) f n + twistPattern (r*M) c n = 0) :
    let a := fieldEmbedding (r*M) f.toMul.val * (twistGenerator (Nat.mul_pos hp.out.pos mp) (orr.mul odd) c w).value
    ∃ (v k : tower) (θ : Gamma0 M →* Mu), v ≠ 0 ∧ k ≠ 0 ∧ a = towerMultiply hp.out.pos v * k^2 ∧
      ∀ g : Gamma0 M, modularGroupAction g.val v = (towerMu (θ g)).val * v :=
  eta_twist_dilation_of_translation_square orr mp odd cop f c w
    (supported_twist_translation_square hp.out.pos orr _ (orr.mul odd) f inside c w support)

end OggCES.J0.DyadicCohomology

