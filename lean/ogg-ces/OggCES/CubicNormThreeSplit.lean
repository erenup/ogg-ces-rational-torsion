import OggCES.CubicRationalTwist
import OggCES.CubicDeepInteriorOrder

/-! # The U₃ norm separates the two pieces in the deep-level induction -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier PadicDisc ParabolicNorm FourierDivisor LargePrime

private theorem inclusion_fourier {K : Type*} [Field K] {S T : Subfield K} (d : S ≤ T) (f : Additive Sˣ) :
    (Units.map T.subtype.toMonoidHom).toAdditive ((Units.map (Subfield.inclusion d).toMonoidHom).toAdditive f) =
      (Units.map S.subtype.toMonoidHom).toAdditive f := rfl

/-- The forgetful map preserves the Fourier expansion at infinity and therefore its Euler pattern. -/
theorem pattern_forget {M N : ℕ} (d : M ∣ N) (p : ℕ) [Fact p.Prime] (f : Functions M) :
    rationalFourierPattern p N (Forgetful.pullFunctions d f) = rationalFourierPattern p M f := by
  have e : fourier N (Forgetful.pullFunctions d f) = fourier M f := inclusion_fourier (jField_mono d) f
  exact congrArg (fun x ↦ Weierstrass.pattern p (padic p x)) e

private theorem masked_depletion {s : ℕ} {a b : ℕ → ZMod 3} (mask : ℕ → Prop) [DecidablePred mask]
    (stable : ∀ n, mask (n*s) ↔ mask n) (masked : ∀ n, b n = if mask n then a n else 0)
    (dep : patternU s a = 0) : patternU s b = 0 := by
  funext n
  have h := congrFun dep n
  change (s : ZMod 3)*a (n*s) + (if s ∣ n then 0 else a n) = 0 at h
  change (s : ZMod 3)*b (n*s) + (if s ∣ n then 0 else b n) = 0
  by_cases m : mask n
  · simpa only [masked, stable n, if_pos m] using h
  · simp [masked, stable n, m]

set_option maxHeartbeats 1000000 in
/-- For L=3M divisible by nine, F=U₃f lies in the lower field and has triple open divisor.
The quotient g=f/F on the upper curve has triple open divisor and retains exactly the
coefficients indexed by multiples of three. Both factors preserve each away-from-three depletion. -/
theorem norm_three_split {M : ℕ} (mp : 0 < M) (three : 3 ∣ M) (f : Functions (3*M))
    (inside : InteriorMultiple 3 f) :
    let np := Nat.mul_pos (by decide : 0 < 3) mp
    let F := fieldNorm mp (by decide : Nat.Prime 3) f
    let g := f - Forgetful.pullFunctions (dvd_mul_left M 3) F
    Allowed (openDivisor mp.ne') 3 F ∧ Allowed (openDivisor np.ne') 3 g ∧
      (∀ n, rationalFourierPattern 3 M F n = if 3 ∣ n then 0 else rationalFourierPattern 3 (3*M) f n) ∧
      (∀ n, rationalFourierPattern 3 (3*M) g n = if 3 ∣ n then rationalFourierPattern 3 (3*M) f n else 0) ∧
      ∀ s : ℕ, s.Prime → s ≠ 3 → patternU s (rationalFourierPattern 3 (3*M) f) = 0 →
        patternU s (rationalFourierPattern 3 M F) = 0 ∧ patternU s (rationalFourierPattern 3 (3*M) g) = 0 := by
  let prime : Nat.Prime 3 := by decide
  let np := Nat.mul_pos prime.pos mp
  let F := fieldNorm mp prime f
  let inc := Forgetful.pullFunctions (dvd_mul_left M 3)
  let g := f - inc F
  let e := rationalFourierPattern 3 (3*M) f
  obtain ⟨D, hd⟩ := (open_iff_interior_nine np (Nat.mul_dvd_mul_left 3 three) f).mpr inside
  have df : openDivisor mp.ne' F = 3 • BadHecke.pushDivisor (r := 3) mp D := by
    rw [show openDivisor mp.ne' F = _ from fieldNorm_divisor mp prime f, hd, map_nsmul]
  have dg : Allowed (openDivisor np.ne') 3 g := by
    let P := Forgetful.pullDivisor mp.ne' np.ne' (dvd_mul_left M 3)
    refine ⟨D - P (BadHecke.pushDivisor (r := 3) mp D), ?_⟩
    change openDivisor np.ne' (f - Forgetful.pullFunctions (dvd_mul_left M 3) F) = _
    rw [map_sub, Forgetful.pull_principal mp.ne' np.ne', hd, df, map_nsmul, nsmul_sub]
  have pf (n : ℕ) : rationalFourierPattern 3 M F n = if 3 ∣ n then 0 else e n := by
    have eqn := congrFun (fieldNorm_pattern (r := 3) mp 3 three f) n
    simpa only [patternU, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul, zero_add] using eqn
  have pg (n : ℕ) : rationalFourierPattern 3 (3*M) g n = if 3 ∣ n then e n else 0 := by
    change rationalFourierPattern 3 (3*M) (f - Forgetful.pullFunctions (dvd_mul_left M 3) F) n = _
    rw [map_sub, Pi.sub_apply, pattern_forget, pf]
    by_cases h : 3 ∣ n <;> simp [h, e]
  refine ⟨⟨_, df⟩, dg, pf, pg, ?_⟩
  intro s hs ne dep
  have ns : ¬3 ∣ s := fun h ↦ ne ((Nat.prime_dvd_prime_iff_eq prime hs).mp h).symm
  have same (n : ℕ) : 3 ∣ n*s ↔ 3 ∣ n := by simp [prime.dvd_mul, ns]
  refine ⟨masked_depletion (fun n ↦ ¬3 ∣ n) (fun n ↦ not_congr (same n)) (fun n ↦ ?_) dep,
    masked_depletion (fun n ↦ 3 ∣ n) same pg dep⟩
  change rationalFourierPattern 3 M F n = if ¬3 ∣ n then e n else 0
  rw [pf]
  by_cases h : 3 ∣ n <;> simp [h]

end OggCES.J0.CubicDescent

