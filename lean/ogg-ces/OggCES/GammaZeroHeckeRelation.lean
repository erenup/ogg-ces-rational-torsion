import OggCES.DyadicHeckeRelation
import OggCES.NonexceptionalHeckePattern

/-! # Lemma H of the manuscript for Γ₀(N) -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open ModularCurve IntegralFourier LargePrime PadicDisc FourierDivisor

variable (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime]
local notation "hn" => NeZero.ne N

/-- At every good prime r, the Euler pattern of a rational function whose
open divisor is divisible by ℓ satisfies e(nr) = e(n). -/
theorem gammaZero_hecke_relation (f : Functions N) (allowed : Allowed (openDivisor hn) ℓ f)
    (r : ℕ) (hr : r.Prime) (good : ¬ r ∣ N) :
    ∀ n > 0, rationalFourierPattern ℓ N f (n*r) = rationalFourierPattern ℓ N f n := by
  by_cases eqn : r = 2 ∧ ℓ = 2
  · obtain ⟨rfl,rfl⟩ := eqn
    exact dyadic_hecke_relation N good f allowed
  · exact hecke_relation_of_nonexceptional hr good (by tauto) f allowed

/-- For any prime ℓ and any positive level, the pattern on positive indices
depends only on the factors of the index supported on the level. -/
theorem gammaZero_hecke_pattern_levelPart (f : Functions N) (allowed : Allowed (openDivisor hn) ℓ f) :
    ∀ n > 0, rationalFourierPattern ℓ N f n = rationalFourierPattern ℓ N f (levelPart N n) := by
  let e := rationalFourierPattern ℓ N f
  apply hecke_pattern_levelPart
  intro r hr good n hn'
  have step : ∀ m > 0, e (m*r) = e m := gammaZero_hecke_relation N ℓ f allowed r hr good
  change patternU r e n + patternB r e n = e n + (r : ZMod ℓ) * e n
  rw [patternU,patternB,step n hn']
  by_cases hd : r ∣ n
  · have prev := step (n/r) (Nat.div_pos (Nat.le_of_dvd hn' hd) hr.pos)
    rw [Nat.div_mul_cancel hd] at prev
    simp only [hd,if_true,add_zero,← prev]
    exact add_comm ..
  · simp only [hd,if_false,add_zero]
    exact add_comm ..

end OggCES.J0.UpstreamModular
