import OggCES.CubicDepletedOpenStep
import OggCES.TernarySingleThreeInduction
import OggCES.CubicTwoThreePrimary

/-! # The unconditional cubic factorization for levels with no prime 2 modulo 3 -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime TernaryUnits PadicDisc

set_option maxHeartbeats 1200000 in
private theorem step_with_split_primes {B : ℕ} (bp : 0 < B) (three : 3 ∣ B)
    (at_one : OggCES.UnitFactorization (openDivisor (Nat.mul_pos (by decide : 0 < 3) bp).ne') 3)
    (lower : ∀ E (ep : 0 < E), GoodFactors E → OggCES.UnitFactorization (openDivisor (Nat.mul_pos bp ep).ne') 3)
    {N D : ℕ} (np : 0 < N) (shape : N = 3*B*D) (good : GoodFactors D) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  have base {L E : ℕ} (lp : 0 < L) (ep : 0 < E) (eqn : L = 3*(B*E)) (ge : GoodFactors E)
      (f : Functions L) (hf : Allowed (openDivisor lp.ne') 3 f)
      (de : ∀ r, r.Prime → r ∣ E → r^2 ∣ E ∧ Depleted r (rationalFourierPattern 3 L f)) :
      Splits (openDivisor lp.ne') 3 f := by
    by_cases unit : E = 1
    · have ls : L = 3*B := by rw [eqn,unit,Nat.mul_one]
      clear eqn
      subst L
      obtain ⟨A,hA⟩ := hf
      exact at_one f A hA
    subst L
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd unit
    obtain ⟨sq,dep⟩ := de r hr dr
    have ne : r ≠ 3 := by
      intro e
      have h := ge r hr dr
      rw [e] at h
      exact (by decide : (3:ZMod 3) ≠ 1) h
    let _ : Fact r.Prime := ⟨hr⟩
    apply splits_depleted_of_open_factorization (Nat.mul_pos bp ep) (dvd_mul_of_dvd_left three E) ne
      (dvd_mul_of_dvd_right sq B) (lower E ep ge) f (interior_of_open lp f hf)
    funext n
    cases n with
    | zero => simp [patternU,show rationalFourierPattern 3 (3*(B*E)) f 0 = 0 by rfl]
    | succ n => exact dep _ (Nat.succ_pos n)
  intro f A hA
  exact splits_by_depletion_all (Nat.mul_pos (by decide : 0 < 3) bp)
    (fun E ep ge ↦ base (by positivity) ep (Nat.mul_assoc 3 B E) ge) D 1 D N
    (Nat.mul_one D).symm shape np good f ⟨A,hA⟩ (fun r hr h ↦ (hr.not_dvd_one h).elim)

/-- The power of three is arbitrary. No input about the rational torsion at a
shallower level is needed if every prime dividing D is one modulo three. -/
theorem cubic_factorization_split_factors (v : ℕ) {D N : ℕ} (dp : 0 < D) (ge : GoodFactors D)
    (np : 0 < N) (shape : N = 3^v*D) : OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  induction v generalizing N D with
  | zero =>
    have e : N = D := by simpa using shape
    clear shape
    subst N
    exact cubic_factorization_good dp ge
  | succ v ih =>
    cases v with
    | zero =>
      have e : N = 3*D := by simpa using shape
      clear shape
      subst N
      exact cubic_factorization_three_good dp ge
    | succ k =>
      let B := 3^(k+1)
      have bp : 0 < B := by dsimp [B]; positivity
      have three : 3 ∣ B := ⟨3^k,by dsimp [B]; ring⟩
      refine step_with_split_primes bp three ?_ ?_ np (shape.trans (by dsimp [B]; ring)) ge
      · have base {L : ℕ} (lp : 0 < L) (e : L = 3^(k+2)*2^0) :
            OggCES.UnitFactorization (openDivisor lp.ne') 3 := by
          subst L
          exact cubic_factorization_two_three_all 0 (k+2)
        exact base (Nat.mul_pos (by decide : 0 < 3) bp) (by dsimp [B]; ring)
      · intro E ep good
        exact ih ep good (Nat.mul_pos bp ep) rfl

/-- The open-divisor conclusion of Theorem C(ii) at every positive level
whose prime factors other than three are one modulo three. -/
theorem cubic_factorization_without_inert {N : ℕ} (np : 0 < N)
    (factors : ∀ q : ℕ, q.Prime → q ∣ N → q ≠ 3 → (q:ZMod 3) = 1) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  apply cubic_factorization_split_factors (N.factorization 3) (Nat.ordCompl_pos 3 np.ne') _ np
    (Nat.ordProj_mul_ordCompl_eq_self N 3).symm
  intro q hq dv
  exact factors q hq (dv.trans (Nat.ordCompl_dvd N 3)) (fun e ↦ Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) np.ne' (e ▸ dv))

end OggCES.J0.CubicDescent

namespace OggCES.J0.UpstreamModular

/-- Theorem A at three on each actual modular Jacobian in this family,
including arbitrary powers of three in its level. -/
theorem three_primary_without_inert (N : ℕ) [NeZero N]
    (factors : ∀ q : ℕ, q.Prime → q ∣ N → q ≠ 3 → (q:ZMod 3) = 1) :
    let P := AddCommGroup.primaryComponent (rationalJZero N) 3
    AddCommGroup.torsion (rationalJZero N) ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P :=
  primary_equalities_of_open_factorization (by decide : Nat.Prime 3)
    (CubicDescent.cubic_factorization_without_inert (NeZero.pos N) factors)

end OggCES.J0.UpstreamModular

