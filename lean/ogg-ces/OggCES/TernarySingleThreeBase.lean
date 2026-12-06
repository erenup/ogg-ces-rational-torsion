import OggCES.TernaryUnramifiedInduction
import OggCES.GenusZeroUnitFactorization

/-! # The depleted base at levels with a single factor of three -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor PadicDisc LargePrime
local notation "pat" => rationalFourierPattern 3

theorem single_depth {D : ℕ} (good : GoodFactors D) : ¬9 ∣ 3*D := by
  have nt := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp (good_coprime_three good)
  exact fun dv ↦ nt (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) (show 3*3 ∣ 3*D from dv))

/-- If all the primes of D have already been depleted, E3(a) clears the
coefficients prime to three. Norm descent then uses the degree-four
projection to X₀(D). The empty case D=1 follows from genus zero. -/
theorem splits_depleted_three_base {D : ℕ} (hp : 0<D) (good : GoodFactors D) (f : Functions (3*D))
    (allowed : Allowed (openDivisor (Nat.mul_pos (by decide : 0<3) hp).ne') 3 f)
    (depleted : ∀ r, r.Prime → r ∣ D → r^2 ∣ D ∧ Depleted r (pat (3*D) f)) :
    Splits (openDivisor (Nat.mul_pos (by decide : 0<3) hp).ne') 3 f := by
  by_cases one : D = 1
  · subst D
    obtain ⟨E,hE⟩ := allowed
    exact UpstreamModular.unit_factorization_genus_zero (N:=3) (by decide) 3 f E hE
  let pos := Nat.mul_pos (by decide : 0<3) hp
  let _ : NeZero (3*D) := ⟨pos.ne'⟩
  have prime : Nat.Prime 3 := by decide
  have nt := prime.coprime_iff_not_dvd.mp (good_coprime_three good)
  have dv : 3 ∣ 3*D := dvd_mul_right _ _
  let e := pat (3*D) f
  let ε (m : ℕ) := if 3 ∣ m then 0 else e m
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨sq,dep⟩ := depleted r hr dr
  have ne : r ≠ 3 := fun he ↦ nt (he ▸ dr)
  have top : ε (3*D)=0 := if_pos dv
  have middle : ε D=0 := (if_neg nt).trans (square_zero hr ne dep hp sq)
  obtain ⟨u,hu,up⟩ := e3_three_good hp good ε top middle
  have trunc (n : ℕ) (hn : 0<n) (dn : ¬3 ∣ n) : e n = e (n.gcd (3*D)) := by
    apply gcd_of_depleted_factors _ hn (UpstreamModular.gammaZero_hecke_relation (3*D) 3 f allowed)
    intro q hq dq dL
    have ne' : q ≠ 3 := fun he ↦ dn (he ▸ dq)
    have dD : q ∣ D := (hq.dvd_mul.mp dL).resolve_left (fun h ↦ ne' ((Nat.prime_dvd_prime_iff_eq hq prime).mp h))
    obtain ⟨sq',dep'⟩ := depleted q hq dD
    exact ⟨ne',sq'.trans (dvd_mul_left D 3),dep'⟩
  have supp (n : ℕ) (hn : 0<n) (dn : ¬3 ∣ n) : pat (3*D) (f-u) n =0 := by
    have ng : ¬3 ∣ n.gcd (3*D) := fun h ↦ dn (h.trans (Nat.gcd_dvd_left ..))
    rw [map_sub,Pi.sub_apply,up,show ε (n.gcd (3*D))=e (n.gcd (3*D)) from if_neg ng]
    exact sub_eq_zero.mpr (trunc n hn dn)
  have gd : Allowed (openDivisor pos.ne') 3 (f-u) := by
    obtain ⟨E,hE⟩ := allowed
    exact ⟨E,by simp [hu,hE]⟩
  have quotient : (3*D)/3=D := Nat.mul_div_cancel_left _ (by decide)
  have cop : (ParabolicNorm.indexAt ((3*D)/3) 3).Coprime 3 := by
    rw [quotient,ParabolicNorm.indexAt,if_neg nt]
    decide
  obtain ⟨v,hv,_,diff⟩ := descend_below_nine pos prime dv cop (single_depth good)
    (three_good_index hp good) (f-u) gd supp
  have gp : GoodFactors ((3*D)/3) := by rw [quotient]; exact good
  have low := cubic_factorization_good (Nat.div_pos (Nat.le_of_dvd pos dv) prime.pos) gp
  obtain ⟨E,hE⟩ := hv
  obtain ⟨w,h,zw,eqn⟩ := low v E hE
  rw [eqn] at diff
  have pulled : Splits (openDivisor pos.ne') 3 (pull (3*D) 3 (w+3 • h)) :=
    ⟨pull (3*D) 3 w,pull (3*D) 3 h,by rw [Degeneracy.pull_principal_quotient pos.ne' prime.ne_zero dv,zw,map_zero],by simp⟩
  simpa using splits_add (splits_add diff pulled) (splits_unit hu)

end OggCES.J0.TernaryUnits
