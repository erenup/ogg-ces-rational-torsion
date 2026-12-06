import OggCES.TernaryRealizedFactorization
import OggCES.TernaryLevelIndex
import OggCES.GammaZeroHeckeRelation
import OggCES.CompactLevelOneGeometry

/-! # Cubic factorization for divisor patterns and the depleted base of the induction -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor PadicDisc LargePrime

private theorem pattern_at_zero (N : ℕ) (f : Functions N) : rationalFourierPattern 3 N f 0 = 0 := rfl

private theorem not_nine {N : ℕ} (good : GoodFactors N) : ¬9 ∣ N :=
  fun h ↦ (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp (good_coprime_three good)
    ((by decide : 3 ∣ 9).trans h)

private theorem not_nine_three {N : ℕ} (good : GoodFactors N) : ¬9 ∣ 3*N := by
  have hc := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp (good_coprime_three good)
  exact fun h ↦ hc (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (show 3*3 ∣ 3*N from h))

theorem splits_good_pattern {N : ℕ} (pos : 0 < N) (good : GoodFactors N) (f : Functions N)
    (allowed : Allowed (openDivisor pos.ne') 3 f) (ε : ℕ → ZMod 3) (top : ε N = 0)
    (shape : ∀ n > 0, rationalFourierPattern 3 N f n = ε (n.gcd N)) :
    Splits (openDivisor pos.ne') 3 f := by
  obtain ⟨u,zu,up⟩ := e3_good pos good ε top
  apply splits_of_realized_prime_to_index pos (not_nine good) (good_index pos good) f allowed
  refine ⟨u,zu,funext fun n ↦ ?_⟩
  cases n with
  | zero => exact (pattern_at_zero _ u).trans (pattern_at_zero _ f).symm
  | succ n => exact (up _).trans (shape _ (Nat.succ_pos _)).symm

theorem splits_three_good_pattern {N : ℕ} (pos : 0 < N) (good : GoodFactors N) (f : Functions (3*N))
    (allowed : Allowed (openDivisor (Nat.mul_pos (by decide : 0<3) pos).ne') 3 f) (ε : ℕ → ZMod 3)
    (middle : ε N = 0) (top : ε (3*N) = 0)
    (shape : ∀ n > 0, rationalFourierPattern 3 (3*N) f n = ε (n.gcd (3*N))) :
    Splits (openDivisor (Nat.mul_pos (by decide : 0<3) pos).ne') 3 f := by
  obtain ⟨u,zu,up⟩ := e3_three_good pos good ε top middle
  apply splits_of_realized_prime_to_index (Nat.mul_pos (by decide : 0<3) pos)
    (not_nine_three good) (three_good_index pos good) f allowed
  refine ⟨u,zu,funext fun n ↦ ?_⟩
  cases n with
  | zero => exact (pattern_at_zero _ u).trans (pattern_at_zero _ f).symm
  | succ n => exact (up _).trans (shape _ (Nat.succ_pos _)).symm

/-- The coarse-divisor case of Step 1 of the ternary level induction.
At every prime dividing N its square divides N and the bad-prime U-pattern
of f vanishes. This covers the empty auxiliary set at level one. -/
theorem splits_depleted_base {N : ℕ} (pos : 0 < N) (good : GoodFactors N) (f : Functions N)
    (allowed : Allowed (openDivisor pos.ne') 3 f)
    (depleted : ∀ r, r.Prime → r ∣ N → r^2 ∣ N ∧ Depleted r (rationalFourierPattern 3 N f)) :
    Splits (openDivisor pos.ne') 3 f := by
  by_cases one : N = 1
  · subst N
    obtain ⟨D,hd⟩ := allowed
    exact CompactLevelOne.fourier_factorization 3 f D hd
  let _ : NeZero N := ⟨pos.ne'⟩
  have prime_ne (r : ℕ) (hr : r.Prime) (dr : r ∣ N) : r ≠ 3 := by
    rintro rfl
    exact (hr.coprime_iff_not_dvd.mp (good_coprime_three good)) dr
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨sq,dep⟩ := depleted r hr dr
  apply splits_good_pattern pos good f allowed (rationalFourierPattern 3 N f)
    (square_zero hr (prime_ne r hr dr) dep pos sq)
  intro n hn
  exact gcd_of_depleted_factors _ hn (UpstreamModular.gammaZero_hecke_relation N 3 f allowed)
    (fun q hq _ dq ↦ ⟨prime_ne q hq dq,depleted q hq dq⟩)

/-- At a prime congruent to one, E3(b) removes the pattern off its multiples
and preserves divisibility of the rational open divisor. -/
theorem remove_away {N r : ℕ} (pos : 0 < N) (hr : r.Prime) (dr : r ∣ N) (rt : (r:ZMod 3)=1)
    (f : Functions N) (allowed : Allowed (openDivisor pos.ne') 3 f) (ε : ℕ → ZMod 3)
    (shape : ∀ n > 0, ¬r ∣ n → rationalFourierPattern 3 N f n = ε (n.gcd (ordCompl[r] N))) :
    ∃ u : Functions N, openDivisor pos.ne' u = 0 ∧ Allowed (openDivisor pos.ne') 3 (f-u) ∧
      ∀ n > 0, rationalFourierPattern 3 N (f-u) n = if r ∣ n then rationalFourierPattern 3 N f n else 0 := by
  obtain ⟨u,hu,pat⟩ := e3_away pos hr dr rt ε
  obtain ⟨D,hd⟩ := allowed
  refine ⟨u,hu,⟨D,by rw [map_sub,hu,sub_zero,hd]⟩,fun n hn ↦ ?_⟩
  rw [map_sub,Pi.sub_apply,pat]
  by_cases dv : r ∣ n
  · simp [dv]
  · simp [dv,shape n hn dv]

end OggCES.J0.TernaryUnits
