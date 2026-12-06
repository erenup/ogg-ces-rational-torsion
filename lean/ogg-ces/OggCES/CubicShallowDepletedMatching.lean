import OggCES.CubicDepletedGcdUnits
import OggCES.CubicShallowSupportedDepleted

/-! # Removing a prime from a cubic pattern with a depleted auxiliary factor -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits
local notation "pat" => rationalFourierPattern 3

private theorem mask_depleted {r t : ℕ} (pr : r.Prime) (pt : t.Prime) (ne : r≠t)
    {e : ℕ → ZMod 3} (dep : Depleted t e) (keep : Bool) :
    Depleted t (fun n => if decide (r∣n)=keep then e n else 0) := by
  intro n hn
  have d := dep n hn
  unfold patternU at d ⊢
  by_cases h : decide (r∣n)=keep <;> simp [mul_dvd_iff_left pr pt ne,h,d]

/-- At a positive level with 9 ∤ N, the off-r gcd condition suffices to
remove r whenever at least one other prime was already depleted. The
lower function retains all the auxiliary depletion conditions. -/
theorem shallow_depleted_matching {N r a t : ℕ} (np : 0<N) (depth : ¬9∣N) (pr : r.Prime)
    (dr : r∣N) (fresh : ¬r∣a) (pt : t.Prime) (dt : t∣a) (da : a∣N/r)
    (f : Functions N) (allow : Allowed (openDivisor np.ne') 3 f) (aux : Auxiliary a (pat N f))
    (off : ∀ n>0, ¬r∣n → pat N f n=pat N f (n.gcd N))
    (lower : ∀ v : Functions (N/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd np dr) pr.pos).ne') 3 v →
      Auxiliary a (pat (N/r) v) → Splits (openDivisor (Nat.div_pos (Nat.le_of_dvd np dr) pr.pos).ne') 3 v) :
    Splits (openDivisor np.ne') 3 f := by
  let e := pat N f
  let b (n : ℕ) : ZMod 3 := if r∣n then 0 else e n
  let mp := Nat.div_pos (Nat.le_of_dvd np dr) pr.pos
  have ne : t≠r := fun h => fresh (h ▸ dt)
  obtain ⟨away,sq,dep⟩ := aux t pt dt
  have db : Depleted t b := by simpa [b,e] using mask_depleted pr pt ne.symm dep false
  have dbShape (n : ℕ) (hn : 0<n) (_ : ¬t∣n) : b n=b (n.gcd N) := by
    have iff : r∣n.gcd N ↔ r∣n := ⟨fun d => d.trans (Nat.gcd_dvd_left ..), fun d => Nat.dvd_gcd d dr⟩
    by_cases h : r∣n
    · simp [b,iff,h]
    · simpa [b,iff,h,e] using off n hn h
  have mem := depleted_gcd_realized np pt away ((sq.trans da).trans (Nat.div_dvd_of_dvd dr)) b db (by simp [b]) dbShape
  obtain ⟨u,hu,pu⟩ := mem
  change openDivisor np.ne' u=0 at hu
  change pat N u=b at pu
  let g := f-u
  have hg : Allowed (openDivisor np.ne') 3 g := by
    obtain ⟨D,dD⟩ := allow
    exact ⟨D,by change openDivisor np.ne' (f-u)=_; rw [map_sub,hu,sub_zero,dD]⟩
  have eg (n : ℕ) : pat N g n=if r∣n then e n else 0 := by
    change pat N (f-u) n=_
    rw [map_sub,Pi.sub_apply,pu]
    by_cases h : r∣n <;> simp [b,e,h]
  have dg : Depleted t (pat N g) := by
    have eqn : pat N g=(fun n => if decide (r∣n)=true then e n else 0) := funext fun n => by simp [eg n]
    rw [eqn]
    exact mask_depleted pr pt ne.symm dep true
  have support (n : ℕ) (_ : 0<n) (no : ¬r∣n) : pat N g n=0 := (eg n).trans (if_neg no)
  obtain ⟨v,hv,ev⟩ := shallow_supported_depleted np pr pt depth dr away ne (sq.trans da) g hg support dg
  have eval (n : ℕ) : pat (N/r) v n=e (n*r) := (ev n).trans ((eg _).trans (if_pos (dvd_mul_left _ _)))
  have dv : Auxiliary a (pat (N/r) v) := by
    intro q pq d
    obtain ⟨aq,square,de⟩ := aux q pq d
    exact ⟨aq,square,depleted_subsequence pr pq (fun h => fresh (h ▸ d)) (fun n _ => eval n) de⟩
  obtain ⟨w,hw,pw⟩ := (splits_iff_realized mp v hv).mp (lower v hv dv)
  change openDivisor mp.ne' w=0 at hw
  change pat (N/r) w=pat (N/r) v at pw
  have rem : Splits (openDivisor np.ne') 3 g := (splits_iff_realized np g hg).mpr (by
    refine ⟨pull N r w,?_,funext fun n => ?_⟩
    · change openDivisor np.ne' (pull N r w)=0
      rw [Degeneracy.pull_principal_quotient np.ne' pr.ne_zero dr,hw,map_zero]
    · change pat N (pull N r w) n=pat N g n
      rw [rationalFourierPattern_pull pr dr,patternB,pw]
      by_cases d : r∣n
      · rw [if_pos d,ev,Nat.div_mul_cancel d]
      · rw [if_neg d,eg,if_neg d])
  simpa only [g,sub_add_cancel] using splits_add rem (splits_unit hu)

end OggCES.J0.CubicDescent

