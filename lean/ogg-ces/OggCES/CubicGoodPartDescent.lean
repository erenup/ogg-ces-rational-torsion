import OggCES.TernaryUnramifiedInduction
import OggCES.CubicDepletedInduction

/-! # Lowering the exponent of three in the presence of split primes -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime TernaryUnits PadicDisc

private theorem patternU_eq_zero_of_depleted {L r : ℕ} (f : Functions L)
    (dep : Depleted r (rationalFourierPattern 3 L f)) : patternU r (rationalFourierPattern 3 L f) = 0 := by
  funext n
  cases n with
  | zero =>
    have e : rationalFourierPattern 3 L f 0 = 0 := rfl
    simp [patternU,e]
  | succ n => exact dep _ (Nat.succ_pos n)

/-- Once the factorization at 3B is known, the contribution of primes congruent to
one modulo three at level 3BD reduces to the corresponding family of levels BE.
The lower functions only have to split when E contains a squared, depleted prime. -/
theorem factorization_good_part_step {B : ℕ} (bp : 0 < B) (div : 3 ∣ B)
    (at_one : OggCES.UnitFactorization (openDivisor (Nat.mul_pos (by decide : 0 < 3) bp).ne') 3)
    (lower : ∀ E (ep : 0 < E), GoodFactors E → ∀ r : ℕ, r.Prime → r^2 ∣ E →
      ∀ y : Functions (B*E), InteriorMultiple 3 y → patternU r (rationalFourierPattern 3 (B*E) y) = 0 →
        Splits (openDivisor (Nat.mul_pos bp ep).ne') 3 y)
    {D N : ℕ} (good : GoodFactors D) (np : 0 < N) (shape : N = 3*B*D) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  have base (E : ℕ) (ep : 0 < E) (ge : GoodFactors E) (f : Functions (3*B*E))
      (hf : Allowed (openDivisor (by positivity : 0 < 3*B*E).ne') 3 f)
      (depleted : ∀ r, r.Prime → r ∣ E → r^2 ∣ E ∧ Depleted r (rationalFourierPattern 3 (3*B*E) f)) :
      Splits (openDivisor (by positivity : 0 < 3*B*E).ne') 3 f := by
    by_cases one : E = 1
    · have base_one {L : ℕ} (eqn : L = 3*B) (lp : 0 < L) (f : Functions L)
          (hf : Allowed (openDivisor lp.ne') 3 f) : Splits (openDivisor lp.ne') 3 f := by
        subst L
        obtain ⟨A,hA⟩ := hf
        exact at_one f A hA
      exact base_one (by rw [one,Nat.mul_one]) (by positivity) f hf
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨sq,dep⟩ := depleted r hr dr
    have ne : r ≠ 3 := by
      intro e
      have h := ge r hr dr
      rw [e] at h
      exact (by decide : (3:ZMod 3) ≠ 1) h
    have mp := Nat.mul_pos bp ep
    have three : 3 ∣ B*E := dvd_mul_of_dvd_left div E
    have step {L : ℕ} (eqn : L = 3*(B*E)) (lp : 0 < L) (f : Functions L)
        (hf : Allowed (openDivisor lp.ne') 3 f) (de : Depleted r (rationalFourierPattern 3 L f)) :
        Splits (openDivisor lp.ne') 3 f := by
      subst L
      refine splits_depleted_of_lower mp three {r} ?_ ?_ ?_ f (interior_of_open lp f hf) ?_
      · intro s hs
        obtain rfl : s = r := hs
        exact ⟨hr,ne⟩
      · exact ⟨r,rfl,sq.trans ((dvd_mul_left E B).trans (dvd_mul_left (B*E) 3))⟩
      · intro y hy deps
        exact lower E ep ge r hr sq y hy (deps r rfl)
      · intro s hs
        obtain rfl : s = r := hs
        exact patternU_eq_zero_of_depleted f de
    exact step (Nat.mul_assoc 3 B E) (by positivity) f hf dep
  intro f A hA
  exact splits_by_depletion_all (Nat.mul_pos (by decide : 0 < 3) bp) base D 1 D N
    (Nat.mul_one D).symm shape np good f ⟨A,hA⟩ (fun r hr h ↦ (hr.not_dvd_one h).elim)

end OggCES.J0.CubicDescent

