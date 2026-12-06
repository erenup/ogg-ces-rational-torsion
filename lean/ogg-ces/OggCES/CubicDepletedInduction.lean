import OggCES.CubicDepletedDescent
import OggCES.CubicNormThreeSplit

/-! # The nonempty depleted-prime case in the deep-level induction -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier PadicDisc ParabolicNorm FourierDivisor LargePrime

/-- In case B1 of the deep-level induction the first lower function is exactly U₃f.
Both lower factors retain every away-from-three depletion, without a support assumption on f. -/
theorem depleted_induction_factors {M r : ℕ} [Fact r.Prime] (mp : 0 < M) (three : 3 ∣ M)
    (away : r ≠ 3) (level : r^2 ∣ 3*M) (f : Functions (3*M)) (inside : InteriorMultiple 3 f)
    (dep : patternU r (rationalFourierPattern 3 (3*M) f) = 0) :
    let np := Nat.mul_pos (by decide : 0 < 3) mp
    let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
    let F := fieldNorm mp (by decide : Nat.Prime 3) f
    let P := Forgetful.pullFunctions (dvd_mul_left M 3)
    let δ := (Units.map (degeneracy (by decide : 3 ≠ 0) (dvd_refl (3*M))).toMonoidHom).toAdditive
    ∃ (i : ZMod 3) (v : Functions M) (h : Functions (3*M)),
      Allowed (openDivisor mp.ne') 3 F ∧ InteriorMultiple 3 v ∧
      f = P F + (i.val • rationalEtaNine np nine + δ v + 3 • h) ∧
      ∀ s : ℕ, s.Prime → s ≠ 3 → patternU s (rationalFourierPattern 3 (3*M) f) = 0 →
        patternU s (rationalFourierPattern 3 M F) = 0 ∧ patternU s (rationalFourierPattern 3 M v) = 0 := by
  let prime : Nat.Prime 3 := by decide
  let np := Nat.mul_pos prime.pos mp
  let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  let F := fieldNorm mp prime f
  let P := Forgetful.pullFunctions (dvd_mul_left M 3)
  let g := f-P F
  let δ := (Units.map (degeneracy prime.ne_zero (dvd_refl (3*M))).toMonoidHom).toAdditive
  obtain ⟨lower, high, _, pg, keep⟩ := norm_three_split mp three f inside
  have support (n : ℕ) (_ : 0 < n) (no : ¬3 ∣ n) : rationalFourierPattern 3 (3*M) g n = 0 :=
    (pg n).trans (if_neg no)
  obtain ⟨i, v, h, iv, fac, _, rest⟩ := depleted_descent mp three away level g
    (interior_of_open np g high) support (keep r Fact.out away dep).2
  have eqn : g = i.val • rationalEtaNine np nine + δ v + 3 • h :=
    Additive.toMul.injective (Units.ext fac)
  refine ⟨i, v, h, lower, iv, ?_, fun s hs ne zero ↦ ?_⟩
  · change f = P F + (i.val • rationalEtaNine np nine + δ v + 3 • h)
    rw [← eqn]
    dsimp only [g]
    abel
  · exact ⟨(keep s hs ne zero).1, rest s hs ne (keep s hs ne zero).2⟩

set_option maxHeartbeats 1200000 in
/-- If every lower function in A(M) depleted at I splits, the same is true on X₀(3M)
whenever I contains a prime r with r² ∣ 3M. -/
theorem splits_depleted_of_lower {M : ℕ} (mp : 0 < M) (three : 3 ∣ M) (I : Set ℕ)
    (primes : ∀ s ∈ I, s.Prime ∧ s ≠ 3) (sq : ∃ r ∈ I, r^2 ∣ 3*M)
    (lower : ∀ v : Functions M, InteriorMultiple 3 v →
      (∀ s ∈ I, patternU s (rationalFourierPattern 3 M v) = 0) → Splits (openDivisor mp.ne') 3 v)
    (f : Functions (3*M)) (inside : InteriorMultiple 3 f)
    (dep : ∀ s ∈ I, patternU s (rationalFourierPattern 3 (3*M) f) = 0) :
    Splits (openDivisor (Nat.mul_pos (by decide : 0 < 3) mp).ne') 3 f := by
  let prime : Nat.Prime 3 := by decide
  let np := Nat.mul_pos prime.pos mp
  let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  let t := rationalEtaNine np nine
  let F := fieldNorm mp prime f
  let P := Forgetful.pullFunctions (dvd_mul_left M 3)
  let δ := (Units.map (degeneracy prime.ne_zero (dvd_refl (3*M))).toMonoidHom).toAdditive
  obtain ⟨r, hr, lev⟩ := sq
  let _ : Fact r.Prime := ⟨(primes r hr).1⟩
  obtain ⟨i, v, h, aF, av, fac, keep⟩ := depleted_induction_factors mp three (primes r hr).2 lev f inside (dep r hr)
  have kept (s : ℕ) (m : s ∈ I) := keep s (primes s m).1 (primes s m).2 (dep s m)
  obtain ⟨a, b, da, eb⟩ := lower F (interior_of_open mp F aF) (fun s m ↦ (kept s m).1)
  obtain ⟨c, d, dc, ed⟩ := lower v av (fun s m ↦ (kept s m).2)
  have pa : openDivisor np.ne' (P a) = 0 := by
    change openDivisor np.ne' (Forgetful.pullFunctions (dvd_mul_left M 3) a) = 0
    rw [Forgetful.pull_principal mp.ne' np.ne', da, map_zero]
  have dd : openDivisor np.ne' (δ c) = 0 := by
    change openDivisor np.ne' ((Units.map (degeneracy prime.ne_zero (dvd_refl (3*M))).toMonoidHom).toAdditive c) = 0
    rw [Degeneracy.pull_principal mp.ne' np.ne', dc, map_zero]
  let u := P a + i.val • t + δ c
  refine ⟨u, P b + δ d + h, ?_, ?_⟩
  · change openDivisor np.ne' (P a + i.val • t + δ c) = 0
    rw [map_add, map_add, pa, dd, map_nsmul, (rationalEtaNine_spec np nine).2.1, nsmul_zero, add_zero, add_zero]
  · change f = P F + (i.val • t + δ v + 3 • h) at fac
    rw [fac, eb, ed, map_add, map_nsmul, map_add, map_nsmul, nsmul_add, nsmul_add]
    dsimp only [u]
    abel

end OggCES.J0.CubicDescent

