import OggCES.CubicShallowLevelSteps
import OggCES.CubicThreeInertPrimeBase

/-! # The three-primary rational cuspidal containment at every shallow level -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor UpstreamModular

private theorem shallow_only_three {M : ℕ} (depth : ¬9∣M)
    (only : ∀ q, q.Prime → q∣M → q=3) : M=1 ∨ M=3 := by
  by_cases one : M=1
  · exact Or.inl one
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd one
  obtain rfl := only q pq dq
  obtain ⟨K,rfl⟩ := dq
  have eqn : K=1 := by
    by_contra other
    obtain ⟨s,ps,ds⟩ := Nat.exists_prime_and_dvd other
    obtain rfl := only s ps (ds.trans (dvd_mul_left K 3))
    exact depth (Nat.mul_dvd_mul_left 3 ds)
  exact Or.inr (by rw [eqn,mul_one])

private theorem residue_cases {p : ℕ} (pp : p.Prime) (ne : p≠3) : (p:ZMod 3)=1 ∨ (p:ZMod 3)=-1 := by
  apply (by decide : ∀ x : ZMod 3, x≠0 → x=1 ∨ x=-1)
  exact LargePrime.cast_ne_zero_of_prime pp ne

/-- Every rational modular function at every level not divisible by nine
whose open divisor is a multiple of three splits as a rational modular unit
times the cube of a function in the same rational field. -/
theorem cubic_factorization_all_shallow (N : ℕ) (np : 0<N) (depth : ¬9∣N) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have lower {r : ℕ} (pr : r.Prime) (dr : r∣N) :=
      ih (N/r) (Nat.div_lt_self np pr.one_lt) (Nat.div_pos (Nat.le_of_dvd np dr) pr.pos)
        (fun d => depth (d.trans (Nat.div_dvd_of_dvd dr)))
    by_cases split : ∃ q, q.Prime ∧ q∣N ∧ (q:ZMod 3)=1
    · obtain ⟨q,pq,dq,res⟩ := split
      exact shallow_remove_split_prime np depth pq dq res (lower pq dq)
    by_cases inert : ∃ r, r.Prime ∧ r∣N ∧ (r:ZMod 3)=-1
    · obtain ⟨r,pr,dr,rr⟩ := inert
      let M := N/r
      have mp : 0<M := Nat.div_pos (Nat.le_of_dvd np dr) pr.pos
      have level : N=r*M := (Nat.mul_div_cancel' dr).symm
      have dm : M∣N := Nat.div_dvd_of_dvd dr
      have ne : r≠3 := by rintro rfl; exact (by decide : ((3:ℕ):ZMod 3)≠-1) rr
      have res : r%3=2 := (ZMod.val_natCast 3 r).symm.trans (congrArg ZMod.val rr)
      by_cases repeated : r∣M
      · exact shallow_remove_square np mp level depth pr ne repeated (lower pr dr)
      by_cases other : ∃ s, s.Prime ∧ s∣M ∧ s≠3
      · obtain ⟨s,ps,ds,ns⟩ := other
        have sr := (residue_cases ps ns).resolve_left (fun good => split ⟨s,ps,ds.trans dm,good⟩)
        exact shallow_remove_second_inert np mp level depth pr res (pr.coprime_iff_not_dvd.mpr repeated) ps ds sr (lower pr dr)
      have only (s : ℕ) (ps : s.Prime) (ds : s∣M) : s=3 := by_contra fun ne => other ⟨s,ps,ds,ne⟩
      have atprime {L : ℕ} (lp : 0<L) (e : L=r^1) : OggCES.UnitFactorization (openDivisor lp.ne') 3 := by
        subst L
        exact prime_power_three_factorization pr 1
      have atthree {L : ℕ} (lp : 0<L) (e : L=3*r) : OggCES.UnitFactorization (openDivisor lp.ne') 3 := by
        subst L
        exact cubic_factorization_three_inert_prime pr res
      rcases shallow_only_three (fun d => depth (d.trans dm)) only with one|three
      · exact atprime np (by rw [level,one,mul_one,pow_one])
      · exact atthree np (by rw [level,three,mul_comm])
    · exact cubic_factorization_without_inert np (fun q pq dq ne =>
        (residue_cases pq ne).resolve_right (fun bad => inert ⟨q,pq,dq,bad⟩))

end OggCES.J0.CubicDescent

