import OggCES.CubicShallowDepletedMatching
import OggCES.TernaryUnramifiedInduction

/-! # Cubic factorization of every depleted function at a shallow level -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits
local notation "pat" => rationalFourierPattern 3

private theorem shallow_mul {N r : ℕ} (hr : r.Prime) (ne : r≠3) (depth : ¬9∣N) : ¬9∣N*r := by
  have c : (9:ℕ).Coprime r := ((Nat.coprime_primes Nat.prime_three hr).mpr ne.symm).pow_left 2
  exact fun d => depth (c.dvd_of_dvd_mul_right d)

private theorem factor_shape {N : ℕ} (np : 0<N) (f : Functions N) (fac : Splits (openDivisor np.ne') 3 f)
    (n : ℕ) (hn : 0<n) : pat N f n=pat N f (n.gcd N) := by
  obtain ⟨u,h,hu,rfl⟩ := fac
  simpa [map_nsmul,nsmul_eq_mul,show (3:ZMod 3)=0 from by decide] using (RationalUnit.analyticUnits 3 np).shape np u hu n hn

private theorem transfer_off {L r : ℕ} (pos : 0<L) (hr : r.Prime) (f : Functions L)
    (flat : Functions (L*r)) (fac : Splits (openDivisor (Nat.mul_pos pos hr.pos).ne') 3 flat)
    (hpat : ∀ n>0, pat (L*r) flat n=depletion r (pat L f) n) :
    ∀ n>0, ¬r∣n → pat L f n=pat L f (n.gcd L) := by
  intro n hn dn
  have cop := hr.coprime_iff_not_dvd.mpr dn
  have below : ¬r∣n.gcd L := fun h => dn (h.trans (Nat.gcd_dvd_left n L))
  have ng := Nat.gcd_pos_of_pos_left L hn
  simpa only [cop.gcd_mul_right_cancel_right L,hpat _ hn,hpat _ ng,depletion_of_not_dvd _ dn,
    depletion_of_not_dvd _ below] using factor_shape (Nat.mul_pos pos hr.pos) flat fac n hn

private theorem split_auxiliary (M : ℕ) : ∀ {a L t : ℕ}, L=M*a → ∀ (np : 0<L), ¬9∣L →
    t.Prime → t∣a → ∀ f : Functions L, Allowed (openDivisor np.ne') 3 f →
      Auxiliary a (pat L f) → Splits (openDivisor np.ne') 3 f := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro a L t level np depth pt dt f allow aux
    let _ : NeZero L := ⟨np.ne'⟩
    have mp : 0<M := Nat.pos_of_mul_pos_right (level ▸ np)
    have da : a∣L := level ▸ dvd_mul_left a M
    have lower (r : ℕ) (pr : r.Prime) (dr : r∣L) (fresh : ¬r∣a)
        (off : ∀ n>0, ¬r∣n → pat L f n=pat L f (n.gcd L)) : Splits (openDivisor np.ne') 3 f := by
      have dM := (pr.dvd_mul.mp (level ▸ dr)).resolve_right fresh
      have eqn : L/r=M/r*a := by
        calc L/r=(M/r*a*r)/r := by rw [Nat.mul_right_comm (M/r) a r,Nat.div_mul_cancel dM,level]
             _=_ := Nat.mul_div_cancel _ pr.pos
      apply shallow_depleted_matching np depth pr dr fresh pt dt (eqn ▸ dvd_mul_left a (M/r)) f allow aux off
      exact ih _ (Nat.div_lt_self mp pr.one_lt) eqn (Nat.div_pos (Nat.le_of_dvd np dr) pr.pos)
        (fun d => depth (d.trans (Nat.div_dvd_of_dvd dr))) pt dt
    by_cases some : ∃ r, r.Prime ∧ r∣L ∧ ¬r∣a ∧ r≠3
    · obtain ⟨r,pr,dr,fresh,ne⟩ := some
      have dM : r∣M := (pr.dvd_mul.mp (level ▸ dr)).resolve_right fresh
      let _ : Fact r.Prime := ⟨pr⟩
      obtain ⟨flat,hf,patf⟩ := ((BadHecke.comparison 3 np dr).toTranslationNorm pr).deplete f allow
      have high : Auxiliary (r^2*a) (pat (L*r) flat) := by
        intro q pq d
        rcases pq.dvd_mul.mp d with qr|qa
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq pq pr).mp (pq.dvd_of_dvd_pow qr)
          exact ⟨ne,dvd_mul_right _ _,depleted_congr pq (fun n _ => congrFun
            (patternU_depletion _ pq.pos (cast_ne_zero_of_prime pq ne)) n) patf⟩
        · obtain ⟨qne,sq,dp⟩ := aux q pq qa
          exact ⟨qne,dvd_mul_of_dvd_right sq _,depleted_congr pq
            (depleted_depletion pq pr (fun h => fresh (h ▸ qa)) ne _ dp) patf⟩
      have eqn : L*r=M/r*(r^2*a) := by
        calc L*r=(M/r*r)*a*r := by rw [Nat.div_mul_cancel dM,level]
             _=_ := by ring
      have fac := ih _ (Nat.div_lt_self mp pr.one_lt) eqn (Nat.mul_pos np pr.pos)
        (shallow_mul pr ne depth) pt (dt.trans (dvd_mul_left a (r^2))) flat hf high
      exact lower r pr dr fresh (transfer_off np pr f flat fac patf)
    · have common (q : ℕ) (pq : q.Prime) (dq : q∣L) (ne : q≠3) :
          q≠3 ∧ q^2∣L ∧ Depleted q (pat L f) := by
        have d : q∣a := by_contra fun h => some ⟨q,pq,dq,h,ne⟩
        obtain ⟨qne,square,dp⟩ := aux q pq d
        exact ⟨qne,square.trans da,dp⟩
      have sh (n : ℕ) (hn : 0<n) (free : 3∣n → ¬3∣L) : pat L f n=pat L f (n.gcd L) := by
        apply gcd_of_depleted_factors _ hn (UpstreamModular.gammaZero_hecke_relation L 3 f allow)
        intro q qp dn dl
        exact common q qp dl (fun h => (free (h ▸ dn)) (h ▸ dl))
      by_cases has : 3∣L
      · exact lower 3 Nat.prime_three has (fun d => (aux 3 Nat.prime_three d).1 rfl)
          (fun n hn no => sh n hn (fun d => (no d).elim))
      · obtain ⟨away,square,dep⟩ := aux t pt dt
        exact (splits_iff_realized np f allow).mpr (depleted_gcd_realized np pt away (square.trans da)
          _ dep rfl (fun n hn _ => sh n hn (fun _ => has)))

/-- Every cubic Kummer function with a single bad-prime depletion at a
positive level not divisible by nine splits into a rational unit and a cube. -/
theorem shallow_depleted_splits {N t : ℕ} (np : 0<N) (depth : ¬9∣N) (pt : t.Prime) (ne : t≠3)
    (sq : t^2∣N) (f : Functions N) (allow : Allowed (openDivisor np.ne') 3 f) (dep : Depleted t (pat N f)) :
    Splits (openDivisor np.ne') 3 f := by
  apply split_auxiliary (N/(t^2)) (Nat.div_mul_cancel sq).symm np depth pt
    (dvd_pow_self t (by decide : 2≠0)) f allow
  intro q qp d
  obtain rfl := (Nat.prime_dvd_prime_iff_eq qp pt).mp (qp.dvd_of_dvd_pow d)
  exact ⟨ne,dvd_refl _,dep⟩

/-- Away from each chosen bad prime r ≠ 3 the Euler pattern of an
arbitrary allowed function on a shallow curve has gcd shape. -/
theorem shallow_off_prime_gcd {N r : ℕ} (np : 0<N) (depth : ¬9∣N) (pr : r.Prime)
    (ne : r≠3) (dr : r∣N) (f : Functions N) (allow : Allowed (openDivisor np.ne') 3 f) :
    ∀ n>0, ¬r∣n → pat N f n=pat N f (n.gcd N) := by
  let _ : NeZero N := ⟨np.ne'⟩
  let _ : Fact r.Prime := ⟨pr⟩
  obtain ⟨flat,hf,patf⟩ := ((BadHecke.comparison 3 np dr).toTranslationNorm pr).deplete f allow
  have sq : r^2∣N*r := by simpa only [pow_two] using mul_dvd_mul_right dr r
  have dep := depleted_congr pr (e:=depletion r (pat N f))
    (fun n _ => congrFun (patternU_depletion _ pr.pos (cast_ne_zero_of_prime pr ne)) n) patf
  exact transfer_off np pr f flat (shallow_depleted_splits (Nat.mul_pos np pr.pos)
    (shallow_mul pr ne depth) pr ne sq flat hf dep) patf

end OggCES.J0.CubicDescent

