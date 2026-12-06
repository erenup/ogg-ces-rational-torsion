import OggCES.DyadicTwistedFourierPattern
import OggCES.DyadicEtaTwistArithmetic
import OggCES.DyadicEtaTowerOrders

/-! # Removing the prime-to-r pattern on actual twisted functions -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IntegralFourier FourierDivisor PadicDisc CongruenceFourier CubicCharacter

/-- The pattern is independent of the presentation of the function as a
rational factor times an eta twist. Both presentations are compared in
one width in the arithmetic tower. -/
theorem twisted_pattern_independent {N : ℕ} (np : 0 < N) (odd : Odd N) (f g : Functions N)
    (a b : ℕ → ℤ) (wa : ∑ d ∈ N.divisors, a d=0) (wb : ∑ d ∈ N.divisors, b d=0)
    (eqn : fieldEmbedding N f.toMul.val * (twistGenerator np odd a wa).value =
      fieldEmbedding N g.toMul.val * (twistGenerator np odd b wb).value) :
    rationalFourierPattern 2 N f + twistPattern N a = rationalFourierPattern 2 N g + twistPattern N b := by
  have values := (twistedWidthEight_value np odd f a wa).trans
    ((congrArg Subtype.val eqn).trans (twistedWidthEight_value np odd g b wb).symm)
  have u : twistedWidthEight f a = twistedWidthEight g b :=
    Units.ext ((specialize ℂ).injective ((embedAt (w:=8) (by decide)).injective values))
  have e := (twistedWidthEight_pattern f a).symm.trans ((congrArg
    (fun v : Kˣ ↦ Weierstrass.pattern 2 (padic 2 (Additive.ofMul v))) u).trans (twistedWidthEight_pattern g b))
  funext n
  simpa only [patternB,if_pos (dvd_mul_right 8 n),Nat.mul_div_cancel_left _ (by decide : 0<8)]
    using congrFun e (8*n)

private theorem zeroWeight_sub {N : ℕ} {a b : ℕ → ℤ} (wa : ∑ d ∈ N.divisors, a d=0)
    (wb : ∑ d ∈ N.divisors, b d=0) : ∑ d ∈ N.divisors, (a-b) d=0 := by
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,wa,wb,sub_zero]

theorem twistPattern_sub (N : ℕ) (a b : ℕ → ℤ) : twistPattern N (a-b) = twistPattern N a - twistPattern N b := by
  apply eq_sub_iff_add_eq.mpr
  rw [← twistPattern_add,sub_add_cancel]

private theorem factor_div {N : ℕ} (np : 0<N) (odd : Odd N) (a b : ℕ → ℤ)
    (wa : ∑ d ∈ N.divisors, a d=0) (wb : ∑ d ∈ N.divisors, b d=0) :
    (twistGenerator np odd a wa).value / (twistGenerator np odd b wb).value =
      (twistGenerator np odd (a-b) (zeroWeight_sub wa wb)).value := by
  have nb : (twistGenerator np odd b wb).value ≠ 0 := by
    intro e
    have h := twistGenerator_valuation np odd b wb (⟨Complex.I,by simp⟩ : UpperHalfPlane)
    exact zero_ne_one (by simpa only [e,map_zero] using h)
  apply (div_eq_iff nb).mpr
  rw [← twistGenerator_add]
  simp only [sub_add_cancel]

/-- Step 2(b) of the odd-level induction for an actual twisted function.
The quotient has its original rational factor and an explicitly modified
weight-zero twist. It retains all other depletions. -/
theorem twisted_remove_away {N M r : ℕ} (np : 0<N) (odd : Odd N) (level : M∣N)
    (rp : r.Prime) (bad : r∣N) (f : Functions N) (a : ℕ → ℤ) (wa : ∑ d ∈ N.divisors, a d=0)
    (ε : ℕ → ZMod 2) (away : ∀ n, ¬r∣n → (rationalFourierPattern 2 N f + twistPattern N a) n = ε (n.gcd M)) :
    ∃ (b : ℕ → ℤ) (wb : ∑ d ∈ N.divisors, b d=0) (w' : ∑ d ∈ N.divisors, (a-b) d=0),
      (fieldEmbedding N f.toMul.val * (twistGenerator np odd a wa).value) / (twistGenerator np odd b wb).value =
        fieldEmbedding N f.toMul.val * (twistGenerator np odd (a-b) w').value ∧
      (∀ n, (rationalFourierPattern 2 N f + twistPattern N (a-b)) n =
        if r ∣ n then (rationalFourierPattern 2 N f + twistPattern N a) n else 0) ∧
      ∀ s, ¬r∣s → patternU s (rationalFourierPattern 2 N f + twistPattern N a)=0 →
        patternU s (rationalFourierPattern 2 N f + twistPattern N (a-b))=0 := by
  obtain ⟨b,wb,cut,dep⟩ := etaTwist_deplete_away np level rp bad _ ε away
  refine ⟨b,wb,zeroWeight_sub wa wb,?_,?_⟩
  · rw [mul_div_assoc,factor_div]
  · rw [twistPattern_sub,← add_sub_assoc]
    exact ⟨cut,dep⟩

end OggCES.J0.DyadicCharacter

