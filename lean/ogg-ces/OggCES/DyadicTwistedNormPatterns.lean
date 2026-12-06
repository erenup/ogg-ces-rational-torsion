import OggCES.DyadicEtaPatternOperators
import OggCES.DyadicTwistedPatternDescent
import OggCES.DyadicInteriorHeckePattern
import OggCES.CubicTwistInteriorOrders

/-! # Twisted functions representing the norm and depletion of a binary pattern -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IntegralFourier CongruenceFourier CubicCharacter CubicDescent ParabolicNorm PadicDisc LargePrime

/-- Patterns represented by the paper's functions with even interior orders times
weight-zero cubes of eta products. -/
def TwistedPatternAt (N : ℕ) (e : ℕ → ZMod 2) : Prop :=
  ∃ (f : Functions N) (c : ℕ → ℤ), InteriorMultiple 2 f ∧ (∑ d ∈ N.divisors, c d) = 0 ∧
    e = rationalFourierPattern 2 N f + twistPattern N c

/-- Patterns represented by the weight-zero eta cubes alone. -/
def EtaPatternAt (N : ℕ) (e : ℕ → ZMod 2) : Prop :=
  ∃ c : ℕ → ℤ, (∑ d ∈ N.divisors, c d) = 0 ∧ twistPattern N c = e

theorem binary_patternU_add (r : ℕ) (a b : ℕ → ZMod 2) :
    patternU r (a+b) = patternU r a + patternU r b := by
  funext n
  by_cases h : r ∣ n <;> simp [patternU, h, mul_add]
  ring

theorem binary_patternB_add (r : ℕ) (a b : ℕ → ZMod 2) :
    patternB r (a+b) = patternB r a + patternB r b := by
  funext n
  by_cases h : r ∣ n <;> simp [patternB, h]

theorem binary_odd_cast {r : ℕ} (odd : Odd r) : (r : ZMod 2) = 1 := by
  obtain ⟨k, hk⟩ := odd
  rw [hk]
  push_cast
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]

/-- The ordinary rational field norm has even orders downstairs if the analytic
orders upstairs are even. Dilation identifies it with the translated product. -/
theorem even_interior_fieldNorm {r M : ℕ} [pr : Fact r.Prime] (mp : 0 < M) (bad : r ∣ M)
    (f : Functions (r*M)) (inside : InteriorMultiple 2 f) : InteriorMultiple 2 (fieldNorm mp pr.out f) := by
  let F := fieldNorm mp pr.out f
  apply lower_interior pr.out.pos (normTwist mp pr.out f) F 1 one_ne_zero _
    (norm_twist_interior mp bad f inside)
  rw [one_pow, mul_one]
  exact divide_degeneracy pr.out.pos (dvd_refl (r*M)) F.toMul.val

theorem TwistedPatternAt.norm {M r : ℕ} [pr : Fact r.Prime] (mp : 0 < M) (bad : r ∣ M)
    {e : ℕ → ZMod 2} (he : TwistedPatternAt (r*M) e) : TwistedPatternAt M (patternU r e) := by
  obtain ⟨f, c, inside, w, rfl⟩ := he
  obtain ⟨a, wa, pa⟩ := eta_pattern_norm mp pr.out bad c w
  refine ⟨fieldNorm mp pr.out f, a, even_interior_fieldNorm mp bad f inside, wa, ?_⟩
  rw [fieldNorm_pattern mp 2 bad, pa, binary_patternU_add]

/-- Step 2(a). On the raised level rM the quotient by the translated product
is represented by the pullback of the original rational factor divided by its
twisted norm, together with an eta twist of the prescribed pattern. -/
theorem TwistedPatternAt.deplete {M r : ℕ} [pr : Fact r.Prime] (mp : 0 < M) (odd : Odd r)
    (bad : r ∣ M) {e : ℕ → ZMod 2} (he : TwistedPatternAt M e) :
    TwistedPatternAt (r*M) (depletion r e) := by
  obtain ⟨f, c, inside, w, rfl⟩ := he
  let F := Forgetful.pullFunctions (dvd_mul_left M r) f
  have hf : InteriorMultiple 2 F := by
    intro z
    simpa only [F, fieldEmbedding_pullFunctions] using inside z
  have hn := norm_twist_interior mp bad F hf
  obtain ⟨a, wa, pa⟩ := eta_pattern_inclusion mp (Nat.mul_pos pr.out.pos mp) (dvd_mul_left M r) c w
  obtain ⟨b, wb, pb⟩ := eta_pattern_norm mp pr.out bad a wa
  obtain ⟨d, wd, pd⟩ := eta_pattern_dilation mp pr.out.pos b wb
  refine ⟨F - normTwist mp pr.out F, a-d, ?_, ?_, ?_⟩
  · intro z
    rw [interior_order_sub]
    exact dvd_sub (hf z) (hn z)
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, wa, wd, sub_zero]
  · have pF : rationalFourierPattern 2 (r*M) F = rationalFourierPattern 2 M f := pattern_forget _ 2 f
    rw [map_sub, normTwist_pattern 2 mp bad, pF, twistPattern_sub, pd, pb, pa]
    have form (E : ℕ → ZMod 2) : depletion r E = E - patternB r (patternU r E) := by
      funext n
      simp only [depletion, binary_odd_cast odd, inv_one, one_mul, Pi.sub_apply]
    rw [form, binary_patternU_add, binary_patternB_add]
    abel

end OggCES.J0.DyadicCharacter

