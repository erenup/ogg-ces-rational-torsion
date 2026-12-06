import OggCES.CubicMixedPrimeReduction
import OggCES.CubicSplitPrimeLevels
import Mathlib.Data.Nat.Factorization.Induction

/-! # Reducing the three-primary part at all levels to the shallow inert-prime cases -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open FourierDivisor TernaryUnits CubicDescent

private theorem split_level (N : ℕ) : 0 < N → ∃ v K D : ℕ, 0 < K ∧ 0 < D ∧
    (∀ q : ℕ, q.Prime → q ∣ K → (q:ZMod 3)=2) ∧ GoodFactors D ∧ N=3^v*K*D := by
  induction N using induction_on_primes with
  | zero => omega
  | one =>
    intro _
    exact ⟨0,1,1,by decide,by decide,fun _ h d ↦ (h.not_dvd_one d).elim,
      fun _ h d ↦ (h.not_dvd_one d).elim,by decide⟩
  | prime_mul p n hp ih =>
    intro pos
    obtain ⟨v,K,D,kp,dp,inert,good,shape⟩ := ih (Nat.pos_of_mul_pos_left pos)
    by_cases eq3 : p=3
    · subst p
      exact ⟨v+1,K,D,kp,dp,inert,good,by rw [shape]; ring⟩
    have n0 : (p:ZMod 3) ≠ 0 := fun z ↦ eq3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      ((ZMod.natCast_eq_zero_iff p 3).mp z)).symm
    by_cases one : (p:ZMod 3)=1
    · refine ⟨v,K,p*D,kp,Nat.mul_pos hp.pos dp,inert,?_,by rw [shape]; ring⟩
      intro q hq d
      rcases hq.dvd_mul.mp d with qq | qq
      · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp qq ▸ one
      · exact good q hq qq
    · have two := (by decide : ∀ z : ZMod 3, z ≠ 0 → z ≠ 1 → z=2) _ n0 one
      refine ⟨v,p*K,D,Nat.mul_pos hp.pos kp,dp,?_,good,by rw [shape]; ring⟩
      intro q hq d
      rcases hq.dvd_mul.mp d with qq | qq
      · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp qq ▸ two
      · exact inert q hq qq

/-- The open-divisor cubic factorization at every positive level follows from
rational cuspidal containment at shallow levels having an inert prime divisor. -/
theorem cubic_factorization_of_shallow_inert
    (lower : ∀ (L : ℕ) [NeZero L], ¬9 ∣ L → (∃ s : ℕ, s.Prime ∧ s ∣ L ∧ (s:ZMod 3)=2) →
      AddCommGroup.primaryComponent (rationalJZero L) 3 ≤ rationalCuspidalPoints L)
    (N : ℕ) [NeZero N] : OggCES.UnitFactorization (openDivisor (NeZero.ne N)) 3 := by
  have np := NeZero.pos N
  have prime : Nat.Prime 3 := by decide
  by_cases base : 3 ∣ N
  · obtain ⟨W,hw⟩ := base
    have wp : 0 < W := Nat.pos_of_mul_pos_left (hw ▸ np)
    obtain ⟨k,K,D,kp,dp,inert,good,shape⟩ := split_level W wp
    have eqn : N=3^(k+1)*K*D := by rw [hw,shape]; ring
    by_cases unit : K=1
    · rw [unit,Nat.mul_one] at eqn
      exact cubic_factorization_split_factors _ dp good np eqn
    obtain ⟨s,sp,ds⟩ := Nat.exists_prime_and_dvd unit
    apply mixed_factorization_of_shallow_primary (by omega : 1 < K) inert _ k dp good np eqn
    intro L _ E _ ge es
    have nt : ¬3 ∣ K*E := fun d ↦ (prime.dvd_mul.mp d).elim
      (fun t ↦ (by decide : (3:ZMod 3) ≠ 2) (inert 3 prime t))
      (fun t ↦ (by decide : (3:ZMod 3) ≠ 1) (ge 3 prime t))
    apply lower L
    · intro nine
      rw [es,Nat.mul_assoc] at nine
      exact nt (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) nine)
    · exact ⟨s,sp,es ▸ ds.trans ((dvd_mul_left K 3).trans (dvd_mul_right (3*K) E)),inert s sp ds⟩
  · by_cases has : ∃ s : ℕ, s.Prime ∧ s ∣ N ∧ (s:ZMod 3)=2
    · exact (open_factorization_iff_primary (N:=N) prime).mpr (lower N (fun nine ↦ base ((by decide : 3 ∣ 9).trans nine)) has)
    apply cubic_factorization_without_inert np
    intro q hq dq ne
    have n0 : (q:ZMod 3) ≠ 0 := fun z ↦ ne ((Nat.prime_dvd_prime_iff_eq prime hq).mp
      ((ZMod.natCast_eq_zero_iff q 3).mp z)).symm
    exact (by decide : ∀ z : ZMod 3, z ≠ 0 → z ≠ 2 → z=1) _ n0 (fun e ↦ has ⟨q,hq,dq,e⟩)

/-- Theorem A at three on every modular Jacobian from the shallow cases supplied
by Yoo's theorem in the paper. -/
theorem three_primary_of_shallow_inert
    (lower : ∀ (L : ℕ) [NeZero L], ¬9 ∣ L → (∃ s : ℕ, s.Prime ∧ s ∣ L ∧ (s:ZMod 3)=2) →
      AddCommGroup.primaryComponent (rationalJZero L) 3 ≤ rationalCuspidalPoints L)
    (N : ℕ) [NeZero N] :
    let P := AddCommGroup.primaryComponent (rationalJZero N) 3
    AddCommGroup.torsion (rationalJZero N) ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P :=
  primary_equalities_of_open_factorization (by decide : Nat.Prime 3) (cubic_factorization_of_shallow_inert lower N)

end OggCES.J0.UpstreamModular

