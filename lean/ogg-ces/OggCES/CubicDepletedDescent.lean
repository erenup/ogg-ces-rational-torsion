import OggCES.CubicEtaNineIdentity
import OggCES.CubicDepletedEtaDescent

/-! # Descent at three for depleted functions (Lemma D3) -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier PadicDisc FourierDivisor TernaryUnits WithZero

/-- Divisibility of interior orders is preserved on dividing by a natural power
of another rational function with the same divisibility. -/
theorem interior_sub_nsmul {N n : ℕ} {f u : Functions N} (hf : InteriorMultiple n f)
    (hu : InteriorMultiple n u) (i : ℕ) : InteriorMultiple n (f-i • u) := by
  have val : (f-i • u).toMul.val = f.toMul.val/u.toMul.val^i := by simp [toMul_sub, toMul_nsmul]
  intro z
  obtain ⟨a, ha⟩ := hf z
  obtain ⟨b, hb⟩ := hu z
  have nf := (map_ne_zero (towerValuation z)).mpr ((map_ne_zero (fieldEmbedding N)).mpr f.toMul.ne_zero)
  have nu := (map_ne_zero (towerValuation z)).mpr ((map_ne_zero (fieldEmbedding N)).mpr u.toMul.ne_zero)
  refine ⟨a - i*b, ?_⟩
  rw [val, map_div₀, map_pow, map_div₀, map_pow, log_div nf (pow_ne_zero _ nu), log_pow, nsmul_eq_mul]
  linear_combination ha - (i : ℤ)*hb

set_option maxHeartbeats 1500000 in
/-- With 9 ∣ 3M and r² ∣ 3M, an r-depleted cubic function supported on the multiples
of three factors as t₉(z)ⁱ v(3z) h(z)³ in the rational function field. The lower
factor v has triple interior orders and retains every prime-to-three depletion. -/
theorem depleted_descent {M r : ℕ} [Fact r.Prime] (mp : 0 < M) (three : 3 ∣ M)
    (away : r ≠ 3) (level : r^2 ∣ 3*M) (f : Functions (3*M)) (inside : InteriorMultiple 3 f)
    (support : ∀ n > 0, ¬3 ∣ n → rationalFourierPattern 3 (3*M) f n = 0)
    (depleted : patternU r (rationalFourierPattern 3 (3*M) f) = 0) :
    let np := Nat.mul_pos (by decide : 0 < 3) mp
    let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
    ∃ (i : ZMod 3) (v : Functions M) (h : Functions (3*M)), InteriorMultiple 3 v ∧
      f.toMul.val = (rationalEtaNine np nine).toMul.val^i.val *
        degeneracy (by decide : 3 ≠ 0) (dvd_refl (3*M)) v.toMul.val * h.toMul.val^3 ∧
      (∀ n, rationalFourierPattern 3 (3*M) f n = patternB 3 (rationalFourierPattern 3 M v) n) ∧
      ∀ s : ℕ, s.Prime → s ≠ 3 → patternU s (rationalFourierPattern 3 (3*M) f) = 0 →
        patternU s (rationalFourierPattern 3 M v) = 0 := by
  let np := Nat.mul_pos (by decide : 0 < 3) mp
  let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  let t := rationalEtaNine np nine
  let δ := degeneracy (by decide : 3 ≠ 0) (dvd_refl (3*M))
  obtain ⟨i, v, h, iv, fac, pat, dep⟩ := depleted_eta_descent mp three away level f inside support depleted
  obtain ⟨u, uv, du⟩ := rationalEtaCube_modular_unit mp three
  have iu : InteriorMultiple 3 u := interior_of_open mp u ⟨0, by rw [du, nsmul_zero]⟩
  have same : rationalFourierPattern 3 M (v-i.val • u) = rationalFourierPattern 3 M v := by
    rw [map_sub, map_nsmul, etaCube_pattern mp three u uv, nsmul_zero, sub_zero]
  refine ⟨i, v-i.val • u, h+i.val • t, interior_sub_nsmul iv iu i.val, ?_, ?_, ?_⟩
  · have q : t.toMul.val^4 = rationalEtaCube np (dvd_mul_right 3 M) * δ u.toMul.val := by
      rw [uv]; exact rationalEtaNine_fourth mp three
    have nz : (δ u.toMul.val)^i.val ≠ 0 := pow_ne_zero _ ((map_ne_zero δ).mpr u.toMul.ne_zero)
    have correct : (rationalEtaCube np (dvd_mul_right 3 M))^i.val =
        (t.toMul.val^i.val)^4 / (δ u.toMul.val)^i.val := by
      apply (eq_div_iff nz).mpr
      rw [← mul_pow, ← q, ← pow_mul, ← pow_mul, Nat.mul_comm 4 i.val]
    have vv : (v-i.val • u).toMul.val = v.toMul.val/u.toMul.val^i.val := by simp [toMul_sub, toMul_nsmul]
    have hh : (h+i.val • t).toMul.val = h.toMul.val*t.toMul.val^i.val := by simp [toMul_add, toMul_nsmul]
    change f.toMul.val = t.toMul.val^i.val * δ (v-i.val • u).toMul.val * (h+i.val • t).toMul.val^3
    rw [vv, hh, map_div₀, map_pow, fac, correct]
    ring
  · intro n
    rw [same]
    exact pat n
  · intro s hs ne zero
    rw [same]
    exact dep s hs ne zero

end OggCES.J0.CubicDescent

