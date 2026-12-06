import OggCES.CubicDeepInteriorOrder

/-! # Translation and descent for the paper's group A(L) at levels 9 ∣ L -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier PadicDisc CongruenceSubgroup

/-- The supported Euler pattern and the original analytic definition of
A(L) give a root character, including its congruence period and its
reflection law. -/
theorem translation_character_of_interior {M : ℕ} (mp : 0<M) (three : 3 ∣ M) (f : Functions (3*M))
    (inside : InteriorMultiple 3 f)
    (support : ∀ n>0, ¬3 ∣ n → rationalFourierPattern 3 (3*M) f n = 0) :
    let x := (ParabolicNorm.dividedUnit (by decide : 0<3) f).val
    ∃! χ, IsTranslationCharacter M x χ ∧
      (∃ m : ℕ+, ∀ k : descentSubgroup M 3, k.val ∈ Gamma m → χ k=1) ∧
      ∀ k, χ (reflect M k) = χ (conjugate three (translation M) k) := by
  have nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  exact rational_translation_character mp three f
    ((open_iff_interior_nine (Nat.mul_pos (by decide : 0<3) mp) nine f).mpr inside) support

/-- Away from three the depletion condition descends with the pattern. -/
theorem depleted_of_cubic_dilation {K : Type*} [Field K] {r : ℕ} (prime : r.Prime) (away : r≠3)
    {e f : ℕ → K} (dilate : ∀ n, f n = patternB 3 e n) (depleted : patternU r f=0) : patternU r e=0 := by
  have cop : ¬r ∣ 3 := fun dv ↦ away ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp dv |>.resolve_left prime.ne_one)
  funext n
  have h := congrFun depleted (3*n)
  have dn : r ∣ 3*n ↔ r ∣ n := ⟨fun dv ↦ (prime.dvd_mul.mp dv).resolve_left cop,fun dv ↦ dvd_mul_of_dvd_right dv 3⟩
  have ev (t : ℕ) : f (3*t)=e t := by
    rw [dilate,patternB,if_pos (dvd_mul_right 3 t),Nat.mul_div_cancel_left _ (by decide : 0<3)]
  change (r:K)*f (3*n*r)+(if r ∣ 3*n then 0 else f (3*n)) = 0 at h
  simp only [Nat.mul_assoc,ev,dn] at h
  exact h

/-- When the lower level is also divisible by nine, the lower factor
has a divisible open divisor. Every depletion away from three descends
to that same lower factor. -/
theorem cyclic_descent_deep {M : ℕ} (mp : 0<M) (nine : 9 ∣ M) (f : Functions (3*M))
    (inside : InteriorMultiple 3 f) (order : (3:ℤ) ∣ cuspOrder f)
    (trivial : IsTranslationCharacter M (ParabolicNorm.dividedUnit (by decide : 0<3) f).val 1) :
    ∃ (v : Functions M) (h : Functions (3*M)), LargePrime.Allowed (FourierDivisor.openDivisor mp.ne') 3 v ∧
      f.toMul.val = degeneracy (by decide : 3≠0) (dvd_refl (3*M)) v.toMul.val * h.toMul.val^3 ∧
      (∀ n, rationalFourierPattern 3 (3*M) f n = patternB 3 (rationalFourierPattern 3 M v) n) ∧
      ∀ r, r.Prime → r≠3 → patternU r (rationalFourierPattern 3 (3*M) f)=0 →
        patternU r (rationalFourierPattern 3 M v)=0 := by
  obtain ⟨v,h,hv,eqn,pattern⟩ := cyclic_descent mp ((by decide : 3 ∣ 9).trans nine) f inside order trivial
  exact ⟨v,h,(open_iff_interior_nine mp nine v).mpr hv,eqn,pattern,
    fun _ prime away ↦ depleted_of_cubic_dilation prime away pattern⟩

end OggCES.J0.CubicDescent
