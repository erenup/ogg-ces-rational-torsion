import OggCES.CubicDepletedCharacter
import OggCES.CubicDepletedCuspOrder

/-! # Descent of a depleted cubic function after correction by the rational eta unit u_b -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier PadicDisc FourierDivisor LargePrime TernaryUnits

theorem character_quotient {M : ℕ} {x z : tower} {χ ψ : descentSubgroup M 3 →* MuThree}
    (cx : IsTranslationCharacter M x χ) (cz : IsTranslationCharacter M z ψ) :
    IsTranslationCharacter M (x/z) (χ/ψ) := by
  obtain ⟨y, hy, ly⟩ := cx
  obtain ⟨w, hw, lw⟩ := cz
  exact ⟨y/w, by rw [div_pow, hy, hw, map_div₀, div_div_div_comm], multiplier_div ly lw⟩

/-- For a depleted function with trivial c_T the order at infinity is divisible by three. -/
theorem depleted_cusp_order {M r : ℕ} [Fact r.Prime] (mp : 0 < M) (three : 3 ∣ M)
    (away : r ≠ 3) (level : r^2 ∣ 3*M) (f : Functions (3*M)) (inside : InteriorMultiple 3 f)
    (support : ∀ n > 0, ¬3 ∣ n → rationalFourierPattern 3 (3*M) f n = 0)
    (depleted : patternU r (rationalFourierPattern 3 (3*M) f) = 0)
    (trivial : IsTranslationCharacter M (ParabolicNorm.dividedUnit (by decide : 0<3) f).val 1) :
    (3 : ℤ) ∣ cuspOrder f := by
  let tp : 0 < 3 := by decide
  obtain ⟨w, _, insideW, pat, _, order, transfer⟩ := rational_translation_twist mp three away level f inside support
  have nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  have zero : rationalFourierPattern 3 (3*M) w = 0 := by
    rw [pat, depleted]
    funext n
    simp [patternB]
  have kill := cusp_order_of_trivial_kernel mp three w
    ((open_iff_interior_nine (Nat.mul_pos tp mp) nine w).mpr insideW) zero (by simpa using transfer 1 trivial)
  rw [order] at kill
  have cop := (Nat.coprime_primes (Fact.out (p := r.Prime)) (by decide : Nat.Prime 3)).mpr away
  exact cop.symm.isCoprime.dvd_of_dvd_mul_left kill

set_option maxHeartbeats 1200000 in
/-- For 9 ∣ 3M the rational eta unit u_b removes the obstruction to cyclic descent.
The same lower function retains every prime-to-three depletion of the original one. -/
theorem depleted_eta_descent {M r : ℕ} [Fact r.Prime] (mp : 0 < M) (three : 3 ∣ M)
    (away : r ≠ 3) (level : r^2 ∣ 3*M) (f : Functions (3*M)) (inside : InteriorMultiple 3 f)
    (support : ∀ n > 0, ¬3 ∣ n → rationalFourierPattern 3 (3*M) f n = 0)
    (depleted : patternU r (rationalFourierPattern 3 (3*M) f) = 0) :
    let np := Nat.mul_pos (by decide : 0<3) mp
    ∃ (i : ZMod 3) (v : Functions M) (h : Functions (3*M)), InteriorMultiple 3 v ∧
      f.toMul.val = rationalEtaCube np (dvd_mul_right 3 M)^i.val *
        degeneracy (by decide : 3 ≠ 0) (dvd_refl (3*M)) v.toMul.val * h.toMul.val^3 ∧
      (∀ n, rationalFourierPattern 3 (3*M) f n = patternB 3 (rationalFourierPattern 3 M v) n) ∧
      ∀ s : ℕ, s.Prime → s ≠ 3 → patternU s (rationalFourierPattern 3 (3*M) f) = 0 →
        patternU s (rationalFourierPattern 3 M v) = 0 := by
  let tp : 0 < 3 := by decide
  let np := Nat.mul_pos tp mp
  let L := 3*M
  have nine : 9 ∣ L := Nat.mul_dvd_mul_left 3 three
  let E := (towerDivide tp).comp (fieldEmbedding (3*M))
  have divided (a : Functions (3*M)) : (ParabolicNorm.dividedUnit tp a).val = E a.toMul.val := rfl
  obtain ⟨i, cF⟩ := depleted_character_span mp three away level f inside support depleted
  rw [divided f] at cF
  obtain ⟨u, uv, du⟩ := rationalEtaCube_modular_unit np (dvd_mul_right 3 M)
  have pu := etaCube_pattern np (dvd_mul_right 3 M) u uv
  let f' := f - i.val • u
  have val : f'.toMul.val = f.toMul.val/u.toMul.val^i.val := by
    simp [f', toMul_sub, toMul_nsmul]
  have cU : IsTranslationCharacter M (E u.toMul.val) (upperDifference three) := uv ▸ character_eta mp three
  have trivial : IsTranslationCharacter M (ParabolicNorm.dividedUnit tp f').val 1 := by
    change IsTranslationCharacter M (E f'.toMul.val) _
    rw [val, map_div₀, map_pow]
    simpa only [div_self'] using character_quotient cF (character_natpow cU i.val)
  have same : rationalFourierPattern 3 L f' = rationalFourierPattern 3 L f := by
    change rationalFourierPattern 3 L (f - i.val • u) = _
    rw [map_sub, map_nsmul, pu, nsmul_zero, sub_zero]
  have inside' : InteriorMultiple 3 f' := by
    apply (open_iff_interior_nine np nine f').mp
    obtain ⟨D, hd⟩ := (open_iff_interior_nine np nine f).mpr inside
    refine ⟨D, ?_⟩
    change openDivisor np.ne' (f - i.val • u) = _
    rw [map_sub, map_nsmul, du, nsmul_zero, sub_zero, hd]
  have order := depleted_cusp_order mp three away level f' inside'
    (fun n hn no ↦ (congrFun same n).trans (support n hn no)) (by rw [same]; exact depleted) trivial
  obtain ⟨v, h, iv, fac, pat⟩ := cyclic_descent mp three f' inside' order trivial
  have original (n : ℕ) := (congrFun same n).symm.trans (pat n)
  refine ⟨i, v, h, iv, ?_, original, fun s hs ne e ↦ depleted_of_cubic_dilation hs ne original e⟩
  have eqn := (div_eq_iff (pow_ne_zero _ u.toMul.ne_zero)).mp (val.symm.trans fac)
  rw [← uv]
  exact eqn.trans (by ring)

end OggCES.J0.CubicDescent

