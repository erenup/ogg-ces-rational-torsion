import OggCES.CubicTwoInertDepletion
import OggCES.TernaryEqualResidueEtaPair
import OggCES.RationalLevelInduction

/-! # Rational torsion at every product of two primes inert modulo three -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits UpstreamModular

private theorem at_inert_mod_three {p : ℕ} (h : p%3=2) : (p:ZMod 3)=-1 := by
  rw [← ZMod.natCast_mod p 3,h]
  decide

private theorem off_prime_shape {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pr : p%3=2) (qr : q%3=2) (distinct : p≠q) (f : Functions (p*q))
    (allowed : Allowed (openDivisor (Nat.mul_pos pp.pos qp.pos).ne') 3 f) :
    ∀ n>0, ¬p∣n → rationalFourierPattern 3 (p*q) f n=
      if q∣n then rationalFourierPattern 3 (p*q) f q else rationalFourierPattern 3 (p*q) f 1 := by
  let np := Nat.mul_pos pp.pos qp.pos
  let hi := Nat.mul_pos np pp.pos
  let e := rationalFourierPattern 3 (p*q) f
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : NeZero (p*q) := ⟨np.ne'⟩
  have unit : (p:ZMod 3)≠0 := by rw [at_inert_mod_three pr]; decide
  obtain ⟨flat,hf,pat⟩ := ((BadHecke.comparison 3 np (dvd_mul_right p q)).toTranslationNorm pp).deplete f allowed
  let high := rationalFourierPattern 3 (p*q*p) flat
  have agree (n : ℕ) (hn : 0<n) : high n=depletion p e n := pat n hn
  have dep : patternU p high=0 := by
    have dep := depleted_congr pp (e:=depletion p e)
      (fun n _ => congrFun (patternU_depletion e pp.pos unit) n) agree
    funext n
    cases n with
    | zero =>
      change (p:ZMod 3)*high (0*p)+(if p∣0 then 0 else high 0)=0
      rw [Nat.zero_mul,if_pos (dvd_zero p),show high 0=0 from rfl,mul_zero,add_zero]
    | succ n => exact dep _ (Nat.succ_pos n)
  obtain ⟨u,k,hu,eqn⟩ := two_inert_depleted_splits pp qp (at_inert_mod_three pr) qr distinct hi
    (by ring : p*q*p=q*p^2) flat hf dep
  have same : high=rationalFourierPattern 3 (p*q*p) u := by
    funext n
    change rationalFourierPattern 3 (p*q*p) flat n=_
    rw [eqn,map_add,map_nsmul,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,
      show ((3:ℕ):ZMod 3)=0 from by decide,zero_mul,add_zero]
  have shape (n : ℕ) (hn : 0<n) : high n=high (n.gcd (p*q*p)) := by
    rw [same]
    exact (RationalUnit.analyticUnits 3 hi).shape hi u hu n hn
  intro n hn free
  have cop := pp.coprime_iff_not_dvd.mpr free
  have gcd : n.gcd (p*q*p)=n.gcd q := by
    rw [cop.gcd_mul_right_cancel_right (p*q),mul_comm p q,cop.gcd_mul_right_cancel_right q]
  have gfree : ¬p∣n.gcd q := fun d => free (d.trans (Nat.gcd_dvd_left ..))
  have gn := Nat.gcd_pos_of_pos_left q hn
  have shape' := shape n hn
  rw [gcd,agree n hn,agree _ gn,depletion_of_not_dvd _ free,depletion_of_not_dvd _ gfree] at shape'
  change e n=if q∣n then e q else e 1
  by_cases div : q∣n
  · simpa only [div,if_true,Nat.gcd_eq_right div] using shape'
  · simpa only [div,if_false,(qp.coprime_iff_not_dvd.mpr div).symm.gcd_eq_one] using shape'

/-- Factorization into a rational modular unit and a cube on X₀(pq)
for distinct primes p and q congruent to two modulo three. -/
theorem cubic_factorization_two_inert_primes {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pr : p%3=2) (qr : q%3=2) (distinct : p≠q) :
    OggCES.UnitFactorization (openDivisor (N:=p*q) (Nat.mul_pos pp.pos qp.pos).ne') 3 := by
  intro f D hd
  let np := Nat.mul_pos pp.pos qp.pos
  have allowed : Allowed (openDivisor np.ne') 3 f := ⟨D,hd⟩
  let e := rationalFourierPattern 3 (p*q) f
  have off := off_prime_shape pp qp pr qr distinct f allowed
  have pc := at_inert_mod_three pr
  have qc := at_inert_mod_three qr
  have first : pairPattern 1 (p*q) ∈ realized np := by
    apply equal_residue_pair_mem np (one_dvd _) (dvd_refl _)
    · rw [Nat.cast_mul,pc,qc]; norm_num
    · rw [Nat.cast_mul,pc,qc]; norm_num
  have second : pairPattern q p ∈ realized np :=
    equal_residue_pair_mem np (dvd_mul_left q p) (dvd_mul_right p q) (qc.trans pc.symm) (by rw [pc]; decide)
  let a := (e 1/8).val
  let b := ((e q-e 1)/8).val
  obtain ⟨u,hu,patu⟩ := (realized np).add_mem ((realized np).nsmul_mem first a) ((realized np).nsmul_mem second b)
  change openDivisor np.ne' u=0 at hu
  change rationalFourierPattern 3 (p*q) u=a • pairPattern 1 (p*q)+b • pairPattern q p at patu
  have rem : Allowed (openDivisor np.ne') 3 (f-u) := ⟨D,by rw [map_sub,hu,sub_zero,hd]⟩
  have base : OggCES.UnitFactorization (openDivisor qp.ne_zero) 3 := by
    have transport {M L : ℕ} (mp : 0<M) (lp : 0<L) (eqn : M=L)
        (h : OggCES.UnitFactorization (openDivisor mp.ne') 3) :
        OggCES.UnitFactorization (openDivisor lp.ne') 3 := by subst L; exact h
    exact transport (pow_pos qp.pos 1) qp.pos (pow_one q) (prime_power_three_factorization qp 1)
  have split := supported_splits_at_inert_prime pp pr qp.pos ((Nat.coprime_primes pp qp).mpr distinct)
    (dvd_refl q) (qc.trans (by decide)) base (f-u) rem (by
      intro n hn free
      have full : ¬p*q∣n := fun d => free ((dvd_mul_right p q).trans d)
      rw [map_sub,Pi.sub_apply,patu,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
      change e n-(a • pairPattern 1 (p*q) n+b • pairPattern q p n)=0
      have value := off n hn free
      change e n=if q∣n then e q else e 1 at value
      rw [value]
      dsimp only [a,b]
      by_cases hq : q∣n <;>
        simp [nsmul_eq_mul,pairPattern,indicator,free,full,hq,show (8:ZMod 3)≠0 by decide])
  change Splits (openDivisor np.ne') 3 f
  simpa only [sub_add_cancel] using splits_add split (splits_unit hu)

end OggCES.J0.CubicDescent

namespace OggCES.J0.UpstreamModular
open FourierDivisor CubicDescent

/-- The full rational torsion and cuspidal subgroup equalities at every
product of two primes congruent to two modulo three, including equal primes. -/
theorem theoremA_two_inert_primes (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (pr : p%3=2) (qr : q%3=2) :
    AddCommGroup.torsion (rationalJZero (p*q))=geometricCuspidalPoints (p*q) ∧
      geometricCuspidalPoints (p*q)=rationalCuspidalPoints (p*q) := by
  by_cases h : p=q
  · subst q
    have transport {M L : ℕ} [NeZero M] [NeZero L] (eqn : M=L)
        (h : AddCommGroup.torsion (rationalJZero M)=geometricCuspidalPoints M ∧
          geometricCuspidalPoints M=rationalCuspidalPoints M) :
        AddCommGroup.torsion (rationalJZero L)=geometricCuspidalPoints L ∧
          geometricCuspidalPoints L=rationalCuspidalPoints L := by subst L; exact h
    exact transport (pow_two p) (theoremA_prime_power p 2)
  · exact theoremA_of_two_three_factorizations _ (open_factorization_away_three (by decide : 2≠3) _)
      (cubic_factorization_two_inert_primes Fact.out Fact.out pr qr h)

end OggCES.J0.UpstreamModular

