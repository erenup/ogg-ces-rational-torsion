import OggCES.IntegralEulerExponent
import OggCES.FractionNorm
import Mathlib.Data.ZMod.Units

/-! # Good-prime Hecke recurrences at full prime-power precision -/

noncomputable section
namespace OggCES.J0.RationalFourier
open Weierstrass

/-- The exact Hecke identity on integral exponents, before reduction. -/
theorem integral_hecke_exponent {p : ℕ} [Fact p.Prime] (r : ℕ) (hr : r.Prime) (z : (Frac p)ˣ)
    (i : ℕ) : let e := EulerRoot.exponents (unitPart z).val
    EulerRoot.exponents (unitPart (heckeFrac r hr z z)).val i =
      (r:ℤ_[p])*e ((i+1)*r-1) + (if r∣i+1 then e ((i+1)/r-1) else e i) := by
  let y := Units.map (expandFrac p r hr.ne_zero).toMonoidHom z
  change EulerRoot.exponents (unitPart (normFrac r z*y)).val i = _
  rw [map_mul,Units.val_mul,EulerRoot.exponents_mul _ _ (constant_unitPart _) (constant_unitPart _)]
  change EulerRoot.exponents (unitPart (normFrac r z)).val i + EulerRoot.exponents (unitPart y).val i = _
  rw [unitPart_normFrac r hr,coe_dividedUnit,normalize_of_constant_one _ (constant_unitPart z)]
  have exp := unitPart_expand z r hr.ne_zero
  rw [show unitPart y = _ from exp]
  change EulerRoot.exponents (EulerRoot.dividedNorm r (unitPart z).val) i +
    EulerRoot.exponents (PowerSeries.expand r hr.ne_zero (unitPart z).val) i = _
  rw [EulerRoot.exponents_expand _ _ _ (constant_unitPart _),EulerRoot.dividedNorm,EulerRoot.exponents_product]
  by_cases h : r ∣ i+1 <;> simp [EulerRoot.expandExponents,h,nsmul_eq_mul]

/-- For mod p^a coefficients both r=p and invertible r force e(nr)=e(n).
At the residue characteristic the differences along a chain of powers of r
are successively divisible by r, so finite precision kills them. -/
theorem prime_power_hecke_recurrence {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (a : ℕ) (e : ℕ → ZMod (p^a))
    (hecke : ∀ n>0, (r : ZMod (p^a))*e (n*r) + (if r∣n then e (n/r) else e n) =
      (r+1 : ℕ) • e n) : ∀ n>0, e (n*r) = e n := by
  let d (n : ℕ) := e (n*r) - e n
  have next (n : ℕ) (hn : 0<n) : d n = (r : ZMod (p^a))*d (n*r) := by
    have eqn := hecke (n*r) (Nat.mul_pos hn hr.pos)
    rw [if_pos (dvd_mul_left r n),Nat.mul_div_cancel _ hr.pos,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at eqn
    dsimp only [d]
    linear_combination -eqn
  suffices zeros : ∀ n>0, d n = 0 from fun n hn => sub_eq_zero.mp (zeros n hn)
  by_cases eqn : r=p
  · subst r
    have iterate (k n : ℕ) (hn : 0<n) : d n = (p:ZMod (p^a))^k*d (n*p^k) := by
      induction k generalizing n with
      | zero => simp
      | succ k ih =>
        calc
          d n = _ := next n hn
          _ = (p:ZMod (p^a))*((p:ZMod (p^a))^k*d ((n*p)*p^k)) := congrArg ((p:ZMod (p^a))*·) (ih _ (Nat.mul_pos hn hp.pos))
          _ = _ := by rw [pow_succ' (p:ZMod (p^a)),pow_succ' p,mul_assoc n p,mul_assoc]
    intro n hn
    rw [iterate a n hn,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
  · have unit : IsUnit (r:ZMod (p^a)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (((Nat.coprime_primes hr hp).mpr eqn).pow_right a)
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      apply unit.mul_right_inj.mp
      rw [mul_zero]
      by_cases div : r∣n
      · have small := ih (n/r) (Nat.div_lt_self hn hr.one_lt) (Nat.div_pos (Nat.le_of_dvd hn div) hr.pos)
        have rel := next (n/r) (Nat.div_pos (Nat.le_of_dvd hn div) hr.pos)
        rw [Nat.div_mul_cancel div,small] at rel
        exact rel.symm
      · have rel := hecke n hn
        rw [if_neg div,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at rel
        dsimp only [d]
        linear_combination rel

end OggCES.J0.RationalFourier

