import OggCES.CubicRemoveSquareDepletion
import OggCES.CubicTwoPowerPatterns
import OggCES.CubicRealizedAllLevels
import OggCES.GenusZeroUnitFactorization

/-! # Cubic norm descent at all powers of a prime congruent to minus one -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor PadicDisc LargePrime TernaryUnits UpstreamModular

/-- At p ≡ −1 mod 3, a depleted cubic pattern on a prime power is the
value at one off p² and zero at multiples of p². -/
theorem cubic_inert_depleted_pattern {p : ℕ} (prime : p.Prime) (res : (p:ZMod 3) = -1)
    (a : ℕ) (f : Functions (p^a)) (div : Allowed (openDivisor (pow_ne_zero _ prime.ne_zero)) 3 f)
    (dep : patternU p (rationalFourierPattern 3 _ f)=0) (n : ℕ) :
    rationalFourierPattern 3 _ f n = if p^2∣n then 0 else rationalFourierPattern 3 _ f 1 := by
  let e := rationalFourierPattern 3 _ f
  have away : p≠3 := by rintro rfl; exact (by decide : ((3:ℕ):ZMod 3)≠ -1) res
  have coeff {k : ℕ} (kp : 0<k) (hk : ¬p∣k) : e k=e 1 :=
    cubic_coefficient_coprime (pow_pos prime.pos _) f div kp ((prime.coprime_iff_not_dvd.mpr hk).symm.pow_right a)
  by_cases sq : p^2∣n
  · rw [if_pos sq]
    cases n with
    | zero => rfl
    | succ n => exact square_zero prime away (fun n _ ↦ congrFun dep n) (Nat.succ_pos n) sq
  rw [if_neg sq]
  have pos : 0<n := Nat.pos_of_ne_zero (fun eq ↦ sq (eq ▸ dvd_zero _))
  by_cases dv : p∣n
  · obtain ⟨k,rfl⟩ := dv
    have nk : ¬p∣k := fun hk ↦ sq (by simpa [pow_two] using Nat.mul_dvd_mul_left p hk)
    have val := congrFun dep k
    change (p:ZMod 3)*e (k*p) + (if p∣k then 0 else e k) = 0 at val
    rw [if_neg nk,coeff (Nat.pos_of_mul_pos_left pos) nk,res,neg_one_mul] at val
    change e (p*k)=e 1
    rw [Nat.mul_comm]
    linear_combination -val
  · exact coeff pos dv

private theorem depleted_inert_splits {p N : ℕ} (prime : p.Prime) (res : (p:ZMod 3) = -1)
    (a : ℕ) (np : 0<N) (eqn : N=p^a) (sq : p^2∣N) (f : Functions N)
    (div : Allowed (openDivisor np.ne') 3 f) (dep : patternU p (rationalFourierPattern 3 _ f)=0) :
    Splits (openDivisor np.ne') 3 f := by
  subst N
  let e := rationalFourierPattern 3 _ f
  have mem : pairPattern 1 (p^2) ∈ realized np := by
    have rt : ((p^2:ℕ):ZMod 3)=1 := by rw [Nat.cast_pow,res]; norm_num
    simpa only [one_mul] using pair_mem (d:=1) (t:=p^2) np one_pos (pow_pos prime.pos _) rt (by simpa using sq)
  have eqp : (e 1/8).val • pairPattern 1 (p^2)=e := by
    funext n
    change (e 1/8).val • pairPattern 1 (p^2) n=e n
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val]
    have he := cubic_inert_depleted_pattern prime res a f div dep n
    change e n=if p^2∣n then 0 else e 1 at he
    rw [he]
    by_cases dv : p^2∣n <;> simp [pairPattern,indicator,dv,show (8:ZMod 3)≠0 by decide]
  apply (splits_iff_realized np f div).mpr
  change e ∈ realized np
  rw [← eqp]
  exact (realized np).nsmul_mem mem _

/-- For every p ≡ 2 mod 3, the assertion at level p suffices at all powers
of p, including every shallow level appearing in the Yoo reduction. -/
theorem cubic_inert_prime_powers {p : ℕ} (prime : p.Prime) (res : (p:ZMod 3) = -1)
    (base : OggCES.UnitFactorization (openDivisor prime.ne_zero) 3) (b : ℕ) :
    OggCES.UnitFactorization (openDivisor (N:=p^b) (pow_ne_zero _ prime.ne_zero)) 3 := by
  have away : p≠3 := by rintro rfl; exact (by decide : ((3:ℕ):ZMod 3)≠ -1) res
  let : Fact p.Prime := ⟨prime⟩
  suffices lift : ∀ {N : ℕ} (np : 0<N), N=p^b → OggCES.UnitFactorization (openDivisor np.ne') 3 by
    exact lift (pow_pos prime.pos b) rfl
  induction b with
  | zero =>
    intro N np eqn
    obtain rfl : N=1 := by simpa using eqn
    exact unit_factorization_genus_zero (N:=1) (by decide) 3
  | succ a ih =>
    intro N np eqn
    cases a with
    | zero =>
      obtain rfl : N=p := by simpa using eqn
      exact base
    | succ k =>
      let M := p^(k+1)
      have mp : 0<M := pow_pos prime.pos _
      have bad : p∣M := dvd_pow_self p (Nat.succ_ne_zero k)
      have shape : p^(k+1+1)=p*M := pow_succ' p _
      have high := eqn.trans shape
      clear eqn
      subst N
      apply factorization_of_square_depletion mp bad away (ih mp rfl)
      exact depleted_inert_splits prime res (k+1+1) (Nat.mul_pos prime.pos mp) shape.symm
        (by simpa [pow_two] using Nat.mul_dvd_mul_left p bad)

end OggCES.J0.CubicDescent

