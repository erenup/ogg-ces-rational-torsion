import OggCES.CubicShallowDepletionInduction
import OggCES.CubicShallowInertOffUnits
import OggCES.CubicRemoveSquareDepletion

/-! # Lowering a split, repeated, or second inert prime at a shallow level -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits
local notation "pat" => rationalFourierPattern 3

theorem shallow_remove_split_prime {N r : ℕ} (np : 0<N) (depth : ¬9∣N) (pr : r.Prime)
    (dr : r∣N) (res : (r:ZMod 3)=1)
    (low : OggCES.UnitFactorization (openDivisor (Nat.div_pos (Nat.le_of_dvd np dr) pr.pos).ne') 3) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  intro f D hd
  have ne : r≠3 := by rintro rfl; exact (by decide : ((3:ℕ):ZMod 3)≠1) res
  have allow : Allowed (openDivisor np.ne') 3 f := ⟨D,hd⟩
  change Splits _ 3 f
  apply descend_matching_prime_all (a:=1) np pr dr res pr.not_dvd_one f allow
    (fun q hq d => (hq.not_dvd_one d).elim) (shallow_off_prime_gcd np depth pr ne dr f allow)
  rintro v ⟨A,dA⟩ _
  exact low v A dA

theorem shallow_remove_square {N M r : ℕ} (np : 0<N) (mp : 0<M) (level : N=r*M) (depth : ¬9∣N)
    (pr : r.Prime) (ne : r≠3) (dm : r∣M) (low : OggCES.UnitFactorization (openDivisor mp.ne') 3) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  subst N
  let _ : Fact r.Prime := ⟨pr⟩
  apply factorization_of_square_depletion mp dm ne low
  intro g hg dep
  exact shallow_depleted_splits np depth pr ne (by simpa only [pow_two] using Nat.mul_dvd_mul_left r dm)
    g hg (fun n _ => congrFun dep n)

theorem shallow_remove_second_inert {N M r s : ℕ} (np : 0<N) (mp : 0<M) (level : N=r*M) (depth : ¬9∣N)
    (pr : r.Prime) (res : r%3=2) (co : r.Coprime M) (ps : s.Prime) (ds : s∣M) (sr : (s:ZMod 3)=-1)
    (low : OggCES.UnitFactorization (openDivisor mp.ne') 3) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  subst N
  intro f D hd
  have allow : Allowed (openDivisor np.ne') 3 f := ⟨D,hd⟩
  have ne : r≠3 := by omega
  have rr : (r:ZMod 3)=-1 := by rw [← ZMod.natCast_mod r 3,res]; decide
  have off := shallow_off_prime_gcd np depth pr ne (dvd_mul_right r M) f allow
  obtain ⟨u,hu,ev⟩ := shallow_inert_off_prime_unit pr.pos mp (fun d => depth (d.trans (dvd_mul_left M r)))
    ps ds rr sr (pat (r*M) f)
  have rem : Allowed (openDivisor np.ne') 3 (f-u) := ⟨D,by rw [map_sub,hu,sub_zero,hd]⟩
  have split := supported_splits_at_inert_prime pr res mp co ds (sr.trans (by decide)) low (f-u) rem (by
    intro n hn free
    have gc := (pr.coprime_iff_not_dvd.mpr free).gcd_mul_right_cancel_right M
    have o := off n hn free
    have gc' : n.gcd (r*M)=n.gcd M := by rw [mul_comm r M,gc]
    rw [gc'] at o
    rw [map_sub,Pi.sub_apply,ev n free,o,sub_self])
  change Splits _ 3 f
  simpa only [sub_add_cancel] using splits_add split (splits_unit hu)

end OggCES.J0.CubicDescent

