import OggCES.TernaryEtaPatternRealization
import OggCES.LargePrimeInduction

/-! # Realizing cubic gcd patterns with a single depleted prime -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open LargePrime

/-- At every level N, a gcd pattern depleted at a prime t ≠ 3 with t² ∣ N
is the Euler pattern of a rational modular unit. Only the values at indices
prime to t are needed to construct the eta products. -/
theorem depleted_gcd_realized {N t : ℕ} (np : 0<N) (pt : t.Prime) (ne : t≠3) (sq : t^2∣N)
    (e : ℕ → ZMod 3) (dep : Depleted t e) (zero : e 0=0)
    (shape : ∀ n>0, ¬t∣n → e n=e (n.gcd N)) : e ∈ realized np := by
  let D := ordCompl[t] N
  have dp : 0<D := Nat.ordCompl_pos _ np.ne'
  have cop : t.Coprime D := Nat.coprime_ordCompl pt np.ne'
  have nz : (t:ZMod 3)≠0 := cast_ne_zero_of_prime pt ne
  have res := (by decide : ∀ x : ZMod 3, x≠0 → x=1 ∨ x=-1) _ nz
  have tsq : (t:ZMod 3)^2=1 := by rcases res with h|h <;> rw [h] <;> norm_num
  have dt : t∣N := (dvd_pow_self t (by decide : 2≠0)).trans sq
  have rt : ((t^2:ℕ):ZMod 3)=1 := by rwa [Nat.cast_pow]
  let w (s n : ℕ) : ZMod 3 := if s∣n then 0 else e (n.gcd D)
  have w2 : w (t^2) ∈ realized np := away_mem np dp (pow_pos pt.pos _) (cop.pow_left 2) rt
    ((cop.pow_left 2).symm.mul_dvd_of_dvd_of_dvd (Nat.ordCompl_dvd N t) sq) e
  have atfree (n : ℕ) (hn : 0<n) (free : ¬t∣n) : e n=e (n.gcd D) := by
    have co := (pt.coprime_iff_not_dvd.mpr free).pow_left (N.factorization t)
    have eqn := co.gcd_mul_right_cancel_right D
    rw [show D*ordProj[t] N=N from (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self N t)] at eqn
    exact (shape n hn free).trans (congrArg e eqn)
  have values (n : ℕ) : e n=if t^2∣n then 0 else (if t∣n then -(t:ZMod 3) else 1)*e (n.gcd D) := by
    by_cases bad : t^2∣n
    · rw [if_pos bad]
      cases n with
      | zero => exact zero
      | succ n => exact square_zero pt ne dep (Nat.succ_pos n) bad
    rw [if_neg bad]
    have hn : 0<n := Nat.pos_of_ne_zero (fun z => bad (z ▸ dvd_zero _))
    by_cases div : t∣n
    · obtain ⟨k,rfl⟩ := div
      have kp := Nat.pos_of_mul_pos_left hn
      have free : ¬t∣k := fun d => bad (by simpa only [pow_two] using Nat.mul_dvd_mul_left t d)
      have g : (t*k).gcd D=k.gcd D := by simpa only [Nat.gcd_comm D,Nat.mul_comm t k] using cop.gcd_mul_right_cancel_right k
      have eqn := dep k kp
      change (t:ZMod 3)*e (k*t)+(if t∣k then 0 else e k)=0 at eqn
      rw [Nat.mul_comm k t,if_neg free,atfree k kp free] at eqn
      rw [if_pos (dvd_mul_right t k),g]
      linear_combination (t:ZMod 3)*eqn - e (t*k)*tsq
    · rw [if_neg div,one_mul,atfree n hn div]
  rcases res with pos|neg
  · have w1 : w t ∈ realized np := away_mem np dp pt.pos cop pos
      (cop.symm.mul_dvd_of_dvd_of_dvd (Nat.ordCompl_dvd N t) dt) e
    have id : e=w t+w t-w (t^2) := by
      funext n
      rw [values n]
      change _=w t n+w t n-w (t^2) n
      by_cases d : t^2∣n
      · simp [w,d,(dvd_pow_self t (by decide : 2≠0)).trans d]
      · by_cases h : t∣n <;> simp [w,d,h,pos]
    rw [id]
    exact (realized np).sub_mem ((realized np).add_mem w1 w1) w2
  · have id : e=w (t^2) := by
      funext n
      rw [values n]
      by_cases d : t^2∣n <;> simp [w,d,neg]
    exact id ▸ w2

end OggCES.J0.TernaryUnits

