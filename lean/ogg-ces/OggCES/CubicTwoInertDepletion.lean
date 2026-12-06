import OggCES.CubicInertSupportedDescent
import OggCES.GammaZeroThreePrimePowers

/-! # The depleted cubic problem at square times prime inert levels -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits UpstreamModular

/-- The established prime-power Theorem A supplies the open cubic
factorization on every prime-power lower curve. -/
theorem prime_power_three_factorization {p : ℕ} (pp : p.Prime) (a : ℕ) :
    OggCES.UnitFactorization (openDivisor (N:=p^a) (pow_ne_zero _ pp.ne_zero)) 3 := by
  let _ : Fact p.Prime := ⟨pp⟩
  apply (open_factorization_iff_primary Nat.prime_three).mpr
  obtain ⟨hg,hr⟩ := theoremA_prime_power p a
  rw [← hr,← hg]
  rintro x ⟨k,hk⟩
  exact (AddCommGroup.mem_torsion x).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3^k,by positivity,hk⟩)

/-- At q p², depletion at p and the good-prime Hecke relations suffice
to split the function, even though 3 divides the degree of forgetting q. -/
theorem two_inert_depleted_splits {p q N : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pr : (p:ZMod 3)=-1) (qr : q%3=2) (distinct : p≠q) (np : 0<N)
    (level : N=q*p^2) (f : Functions N) (allowed : Allowed (openDivisor np.ne') 3 f)
    (dep : patternU p (rationalFourierPattern 3 N f)=0) : Splits (openDivisor np.ne') 3 f := by
  subst N
  let e := rationalFourierPattern 3 (q*p^2) f
  have coeff (n : ℕ) (free : ¬q∣n) : e n=if p^2∣n then 0 else e 1 := by
    apply depleted_inert_coefficient pp pr (e:=e) rfl dep n
    intro b bp dn pb
    apply cubic_coefficient_coprime np f allowed bp
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(qp.coprime_iff_not_dvd.mpr (fun d => free (d.trans dn))).symm,
       (pp.coprime_iff_not_dvd.mpr pb).symm.pow_right 2⟩
  have pair : pairPattern 1 (p^2) ∈ realized np := by
    have rt : ((p^2:ℕ):ZMod 3)=1 := by rw [Nat.cast_pow,pr]; norm_num
    simpa only [one_mul] using pair_mem (d:=1) (t:=p^2) np one_pos (pow_pos pp.pos _) rt
      (by simpa only [one_mul] using dvd_mul_left (p^2) q)
  obtain ⟨u,hu,pat⟩ := (realized np).nsmul_mem pair (e 1/8).val
  change openDivisor np.ne' u=0 at hu
  change rationalFourierPattern 3 (q*p^2) u=(e 1/8).val • pairPattern 1 (p^2) at pat
  have rem : Allowed (openDivisor np.ne') 3 (f-u) := by
    obtain ⟨D,ord⟩ := allowed
    exact ⟨D,by rw [map_sub,hu,sub_zero,ord]⟩
  have cop := ((Nat.coprime_primes qp pp).mpr distinct.symm).pow_right 2
  have split := supported_splits_at_inert_prime qp qr (pow_pos pp.pos 2) cop
    (dvd_pow_self p (by decide : 2≠0)) (pr.trans (by decide)) (prime_power_three_factorization pp 2) (f-u) rem (by
      intro n _ free
      rw [map_sub,Pi.sub_apply,pat]
      change e n-(e 1/8).val • pairPattern 1 (p^2) n=0
      rw [coeff n free,nsmul_eq_mul,ZMod.natCast_zmod_val]
      by_cases d : p^2∣n <;> simp [d,pairPattern,indicator,show (8:ZMod 3)≠0 by decide])
  simpa only [sub_add_cancel] using splits_add split (splits_unit hu)

end OggCES.J0.CubicDescent

