import OggCES.CubicInertOffPrimeUnits
import OggCES.CubicNormThreeSplit

/-! # Interpolating the off-prime coefficients when three exactly divides the level -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor PadicDisc CubicDescent

private theorem at_single_three {r s K : ℕ} (rp : 0<r) (kp : 0<K) (nt : ¬3∣K)
    (ds : s∣K) (rr : (r:ZMod 3)=-1) (sr : (s:ZMod 3)=-1) (ε : ℕ → ZMod 3) :
    ∃ u : Functions (r*(3*K)), openDivisor (Nat.mul_pos rp (Nat.mul_pos Nat.prime_three.pos kp)).ne' u=0 ∧
      ∀ n, ¬r∣n → rationalFourierPattern 3 (r*(3*K)) u n=ε (n.gcd (3*K)) := by
  let L := r*K
  let lp := Nat.mul_pos rp kp
  let np := Nat.mul_pos rp (Nat.mul_pos Nat.prime_three.pos kp)
  have eqn : r*(3*K)=3*L := by dsimp [L]; ring
  have d : L∣r*(3*K) := eqn ▸ dvd_mul_left L 3
  have lev : 3*L∣r*(3*K) := dvd_of_eq eqn.symm
  obtain ⟨w,hw,ew⟩ := inert_off_prime_unit rp kp nt ds rr sr ε
  obtain ⟨v,hv,ev⟩ := inert_off_prime_unit rp kp nt ds rr sr (fun k => ε (3*k)-ε k)
  let P := Forgetful.pullFunctions d
  let δ := (Units.map (degeneracy Nat.prime_three.ne_zero lev).toMonoidHom).toAdditive
  have du : openDivisor np.ne' (P w+δ v)=0 := by
    change openDivisor np.ne' (Forgetful.pullFunctions d w+(Units.map (degeneracy Nat.prime_three.ne_zero lev).toMonoidHom).toAdditive v)=0
    rw [map_add,Forgetful.pull_principal lp.ne' np.ne',Degeneracy.pull_principal lp.ne' np.ne',hw,hv,map_zero,map_zero,add_zero]
  refine ⟨P w+δ v,du,fun n free => ?_⟩
  rw [map_add,Pi.add_apply,show rationalFourierPattern 3 _ (P w)=rationalFourierPattern 3 L w from pattern_forget d 3 w,
    pattern_of_dilation 3 Nat.prime_three.ne_zero lev v (δ v) rfl n,patternB,ew n free]
  have cop := Nat.prime_three.coprime_iff_not_dvd.mpr nt
  by_cases three : 3∣n
  · obtain ⟨k,rfl⟩ := three
    have fr : ¬r∣k := fun h => free (h.trans (dvd_mul_left k 3))
    have gc : (3*k).gcd K=k.gcd K := by simpa only [Nat.gcd_comm K,Nat.mul_comm 3 k] using cop.gcd_mul_right_cancel_right k
    rw [if_pos (dvd_mul_right 3 k),Nat.mul_div_cancel_left _ Nat.prime_three.pos,ev k fr,gc,Nat.gcd_mul_left]
    abel
  · have gc := (Nat.prime_three.coprime_iff_not_dvd.mpr three).gcd_mul_right_cancel_right K
    rw [if_neg three,add_zero,mul_comm 3 K,gc]

/-- At any shallow level rM with a second inert divisor in M, one can
interpolate an arbitrary function of gcd(n,M) at all indices prime to r. -/
theorem shallow_inert_off_prime_unit {r s M : ℕ} (rp : 0<r) (mp : 0<M) (depth : ¬9∣M)
    (ps : s.Prime) (ds : s∣M) (rr : (r:ZMod 3)=-1) (sr : (s:ZMod 3)=-1) (ε : ℕ → ZMod 3) :
    ∃ u : Functions (r*M), openDivisor (Nat.mul_pos rp mp).ne' u=0 ∧
      ∀ n, ¬r∣n → rationalFourierPattern 3 (r*M) u n=ε (n.gcd M) := by
  by_cases has : 3∣M
  · obtain ⟨K,rfl⟩ := has
    have ne : s≠3 := by intro h; rw [h] at sr; exact (by decide : ((3:ℕ):ZMod 3)≠-1) sr
    have dk := (ps.dvd_mul.mp ds).resolve_left (fun d => ne ((Nat.prime_dvd_prime_iff_eq ps Nat.prime_three).mp d))
    exact at_single_three rp (Nat.pos_of_mul_pos_left mp) (fun h => depth (Nat.mul_dvd_mul_left 3 h)) dk rr sr ε
  · exact inert_off_prime_unit rp mp has ds rr sr ε

end OggCES.J0.TernaryUnits

