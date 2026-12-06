import OggCES.CubicRationalTwist
import OggCES.CubicTwistOrders
import OggCES.CubicTwistCharacterSpan
import OggCES.CubicDeepTranslation

/-! # The twist formula and elimination of the Dirichlet component in cubic descent -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier PadicDisc TernaryUnits LargePrime
open FourierDivisor

private theorem support_twist {K : Type*} [Field K] {r : ℕ} (rp : 0 < r) {e : ℕ → K}
    (supported : ∀ n > 0, ¬3 ∣ n → e n = 0) :
    ∀ n > 0, ¬3 ∣ n → patternB r (patternU r e) n = 0 := by
  intro n hn no
  by_cases div : r ∣ n
  · obtain ⟨k, rfl⟩ := div
    have kp : 0 < k := Nat.pos_of_mul_pos_left hn
    have noK : ¬3 ∣ k := fun hk ↦ no (hk.trans (dvd_mul_left k r))
    have noKr : ¬3 ∣ k*r := by simpa only [Nat.mul_comm k r] using no
    simp [patternB, patternU, Nat.mul_div_cancel_left k rp, supported k kp noK,
      supported (k*r) (Nat.mul_pos kp rp) noKr]
  · simp [patternB, div]

/-- The twist of g on the same rational X₀(3M), with its divisor condition,
Euler exponents, order at infinity, and the translation character of its radical. -/
theorem rational_translation_twist {M r : ℕ} [Fact r.Prime] (mp : 0 < M) (three : 3 ∣ M)
    (away : r ≠ 3) (level : r^2 ∣ 3*M) (f : Functions (3*M)) (inside : InteriorMultiple 3 f)
    (support : ∀ n > 0, ¬3 ∣ n → rationalFourierPattern 3 (3*M) f n = 0) :
    let rp := (Fact.out (p := r.Prime)).pos
    let D := ParabolicNorm.dividedUnit (M := M) (by decide : 0<3)
    ∃ w : Functions (3*M), fieldEmbedding (3*M) w.toMul.val =
        twistProduct rp 1 (fieldEmbedding (3*M) f.toMul.val) ∧ InteriorMultiple 3 w ∧
      rationalFourierPattern 3 (3*M) w = patternB r (patternU r (rationalFourierPattern 3 (3*M) f)) ∧
      (∀ n > 0, ¬3 ∣ n → rationalFourierPattern 3 (3*M) w n = 0) ∧
      cuspOrder w = (r : ℤ) * cuspOrder f ∧
      ∀ χ, IsTranslationCharacter M (D f).val χ → IsTranslationCharacter M (D w).val (χ^r) := by
  have prime : r.Prime := Fact.out
  let tp : 0 < 3 := by decide
  let np := Nat.mul_pos tp mp
  have nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  have cop := (Nat.coprime_primes prime (by decide : Nat.Prime 3)).mpr away
  have sq : r^2 ∣ M := (cop.pow_left 2).dvd_of_dvd_mul_left level
  obtain ⟨w, value, allowed, pat⟩ := rational_twist (r := r) 3 np level f
    ((open_iff_interior_nine np nine f).mpr inside)
  refine ⟨w, value, (open_iff_interior_nine np nine w).mp allowed, pat,
    fun n hn no ↦ (congrFun pat n).trans (support_twist prime.pos support n hn no), ?_, ?_⟩
  · have order := congrArg (fun a : tower ↦ a.val.order) value
    change (fieldEmbedding (3*M) w.toMul.val).val.order =
      (twistProduct prime.pos 1 (fieldEmbedding (3*M) f.toMul.val)).val.order at order
    rw [twistProduct_order _ _ ((map_ne_zero _).mpr f.toMul.ne_zero), embedding_order, embedding_order] at order
    exact_mod_cast order
  · intro χ character
    change IsTranslationCharacter M (towerDivide tp (fieldEmbedding (3*M) w.toMul.val)) _
    rw [value, divide_twistProduct, mul_one]
    exact translation_character_twist away sq (ParabolicNorm.dividedUnit tp f).ne_zero character

/-- Under U_r depletion the translation character is a power of c_T(u_b). -/
theorem depleted_character_span {M r : ℕ} [Fact r.Prime] (mp : 0 < M) (three : 3 ∣ M)
    (away : r ≠ 3) (level : r^2 ∣ 3*M) (f : Functions (3*M)) (inside : InteriorMultiple 3 f)
    (support : ∀ n > 0, ¬3 ∣ n → rationalFourierPattern 3 (3*M) f n = 0)
    (depleted : patternU r (rationalFourierPattern 3 (3*M) f) = 0) :
    ∃ i : ZMod 3, IsTranslationCharacter M (ParabolicNorm.dividedUnit (by decide : 0<3) f).val
      (upperDifference three ^ i.val) := by
  let tp : 0 < 3 := by decide
  obtain ⟨w, _, insideW, pat, _, _, transfer⟩ := rational_translation_twist mp three away level f inside support
  have nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  have zero : rationalFourierPattern 3 (3*M) w = 0 := by
    rw [pat, depleted]
    funext n
    simp [patternB]
  obtain ⟨i, charW⟩ := zero_pattern_character mp three w
    ((open_iff_interior_nine (Nat.mul_pos tp mp) nine w).mpr insideW) zero
  obtain ⟨χ, ⟨charF, _, _⟩, _⟩ := translation_character_of_interior mp three f inside support
  have pow := character_unique (ParabolicNorm.dividedUnit tp w).ne_zero (transfer χ charF) charW
  obtain ⟨j, eqn⟩ := character_power_of_prime_to_three Fact.out away pow
  exact ⟨j, eqn ▸ charF⟩

end OggCES.J0.CubicDescent

