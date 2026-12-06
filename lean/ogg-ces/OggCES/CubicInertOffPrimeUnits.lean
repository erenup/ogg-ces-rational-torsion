import OggCES.TernaryEqualResidueEtaPair
import OggCES.TernaryEtaPatternRealization

/-! # Off-prime cubic Euler exponents on levels with two inert divisors -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor PadicDisc

/-- For r, s ≡ −1 modulo 3 with s ∣ M and M prime to 3, every prescribed
function of gcd(n,M) away from r is realized by a rational modular unit at
level rM. The correction paired with d is r or rs, according to d modulo 3. -/
theorem inert_off_prime_unit {r s M : ℕ} (rp : 0<r) (mp : 0<M) (nt : ¬3∣M) (ds : s∣M)
    (rr : (r:ZMod 3)=-1) (sr : (s:ZMod 3)=-1) (ε : ℕ → ZMod 3) :
    ∃ u : Functions (r*M), openDivisor (Nat.mul_pos rp mp).ne' u=0 ∧
      ∀ n, ¬r∣n → rationalFourierPattern 3 (r*M) u n=ε (n.gcd M) := by
  let np := Nat.mul_pos rp mp
  let partner (d : ℕ) := if (d:ZMod 3)=-1 then r else r*s
  have dv (d : ℕ) : r∣partner d := by dsimp [partner]; split <;> simp
  have term (d : ℕ) (hd : d∈M.divisors) : pairPattern d (partner d) ∈ realized np := by
    have dm := Nat.dvd_of_mem_divisors hd
    have upper : d∣r*M := dm.trans (dvd_mul_left M r)
    have nz : (d:ZMod 3)≠0 := fun z => nt (((ZMod.natCast_eq_zero_iff d 3).mp z).trans dm)
    rcases (by decide : ∀ a : ZMod 3, a≠0 → a=-1 ∨ a=1) _ nz with h|h
    · rw [show partner d=r from if_pos h]
      exact equal_residue_pair_mem np upper (dvd_mul_right _ _) (h.trans rr.symm) (by rw [rr]; decide)
    · have pos : (d:ZMod 3)≠-1 := by rw [h]; decide
      rw [show partner d=r*s from if_neg pos]
      apply equal_residue_pair_mem np upper (Nat.mul_dvd_mul_left r ds)
      · rw [h,Nat.cast_mul,rr,sr]; norm_num
      · rw [Nat.cast_mul,rr,sr]; norm_num
  obtain ⟨a,ha⟩ := mobius_eight ε
  obtain ⟨u,hu,pat⟩ := (realized np).sum_mem fun d hd => (realized np).zsmul_mem (term d hd) (a d)
  change rationalFourierPattern 3 (r*M) u=∑ d ∈ M.divisors, a d • pairPattern d (partner d) at pat
  refine ⟨u,hu,fun n free => ?_⟩
  have off (d : ℕ) : indicator (partner d) n=0 := if_neg (fun h => free ((dv d).trans h))
  rw [pat,Finset.sum_apply]
  calc _=8*(∑ d ∈ M.divisors, (a d:ZMod 3)*indicator d n) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        change a d • pairPattern d (partner d) n=_
        rw [zsmul_eq_mul,pairPattern,off,sub_zero]
        ring
       _=_ := by rw [sum_indicators mp]; exact ha _ (Nat.gcd_pos_of_pos_right _ mp)

end OggCES.J0.TernaryUnits

