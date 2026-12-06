import OggCES.CubicInertSupportedDescent
import OggCES.CubicDepletedOpenStep
import OggCES.CubicSupportedAllLevels

/-! # Supported descent of a depleted cubic Euler pattern at shallow levels -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits
local notation "pat" => rationalFourierPattern 3

/-- Passing to the subsequence at multiples of r commutes with the
U-vanishing condition at a different prime t. -/
theorem depleted_subsequence {r t : ℕ} (pr : r.Prime) (pt : t.Prime) (ne : t≠r)
    {e v : ℕ → ZMod 3} (values : ∀ n>0, v n=e (n*r)) (dep : Depleted t e) : Depleted t v := by
  intro n hn
  simpa only [patternU,values _ hn,values _ (Nat.mul_pos hn pt.pos),mul_dvd_iff_left pt pr ne,
    Nat.mul_right_comm n r t] using dep (n*r) (Nat.mul_pos hn pr.pos)

private theorem interior_supported_pattern {M r t : ℕ} (mp : 0<M) (pr : r.Prime) (pt : t.Prime)
    (cop : r.Coprime M) (inert : r%3=2) (away : t≠3) (ne : t≠r) (sq : t^2∣M)
    (f : Functions (r*M)) (allow : Allowed (openDivisor (Nat.mul_pos pr.pos mp).ne') 3 f)
    (support : ∀ n>0, ¬r∣n → pat (r*M) f n=0) (dep : Depleted t (pat (r*M) f)) :
    ∃ v : Functions M, Allowed (openDivisor mp.ne') 3 v ∧ ∀ n, pat M v n=pat (r*M) f (n*r) := by
  obtain ⟨y,_,inside,_,eval⟩ := supported_descent_at_inert_prime pr inert mp cop f allow support
  have ev (n : ℕ) : pat M y n=pat (r*M) f (n*r) := by
    rw [eval,patternB,if_pos (dvd_mul_left r n),Nat.mul_div_cancel _ pr.pos]
  let _ : Fact t.Prime := ⟨pt⟩
  have dy := depleted_subsequence pr pt ne (fun n _ => ev n) dep
  have full : patternU t (pat M y)=0 := by
    funext n
    cases n with
    | zero => simp [patternU,show pat M y 0=0 from rfl]
    | succ n => exact dy _ (Nat.succ_pos n)
  obtain ⟨v,hv,agree⟩ := exists_open_same_pattern mp away sq y inside full
  exact ⟨v,hv,fun n => (congrFun agree n).trans (ev n)⟩

/-- A function whose Euler exponents are supported on multiples of r
and depleted at t descends with a divisible coarse divisor at level N/r.
This includes the case 3 ∣ r+1 and elliptic points on the lower curve. -/
theorem shallow_supported_depleted {N r t : ℕ} (np : 0<N) (pr : r.Prime) (pt : t.Prime)
    (depth : ¬9∣N) (dr : r∣N) (away : t≠3) (ne : t≠r) (sq : t^2∣N/r)
    (f : Functions N) (allow : Allowed (openDivisor np.ne') 3 f)
    (support : ∀ n>0, ¬r∣n → pat N f n=0) (dep : Depleted t (pat N f)) :
    ∃ v : Functions (N/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd np dr) pr.pos).ne') 3 v ∧
      ∀ n, pat (N/r) v n=pat N f (n*r) := by
  by_cases co : (ParabolicNorm.indexAt (N/r) r).Coprime 3
  · obtain ⟨v,hv,ev,_⟩ := descend_cubic_supported np pr dr co f allow support
    exact ⟨v,hv,ev⟩
  have bad : 3∣ParabolicNorm.indexAt (N/r) r := by
    by_contra no
    exact co (Nat.prime_three.coprime_iff_not_dvd.mpr no).symm
  have free : ¬r∣N/r := by
    intro div
    rw [ParabolicNorm.indexAt,if_pos div] at bad
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp bad
    exact depth (show 9∣N by simpa only [Nat.mul_div_cancel' dr] using Nat.mul_dvd_mul_left 3 div)
  rw [ParabolicNorm.indexAt,if_neg free] at bad
  have inert : r%3=2 := by omega
  have lower {L M : ℕ} (mp : 0<M) (lp : 0<L) (level : L=r*M) (co : r.Coprime M) (square : t^2∣M)
      (g : Functions L) (hg : Allowed (openDivisor lp.ne') 3 g)
      (sup : ∀ n>0, ¬r∣n → pat L g n=0) (de : Depleted t (pat L g)) :
      ∃ v : Functions M, Allowed (openDivisor mp.ne') 3 v ∧ ∀ n, pat M v n=pat L g (n*r) := by
    subst L
    exact interior_supported_pattern mp pr pt co inert away ne square g hg sup de
  exact lower (Nat.div_pos (Nat.le_of_dvd np dr) pr.pos) np (Nat.mul_div_cancel' dr).symm
    (pr.coprime_iff_not_dvd.mpr free) sq f allow support dep

end OggCES.J0.CubicDescent

