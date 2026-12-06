import OggCES.CubicRealizedAllLevels
import OggCES.CubicNormPatternDescent
import OggCES.RationalLevelInduction

/-! # Cubic norm descent at every positive level -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor PadicDisc LargePrime

/-- If the projection degree is prime to three, a supported cubic Euler pattern
descends along z ↦ rz, with a rational unit times a rational cube as residual factor. -/
theorem descend_cubic_supported {N r : ℕ} (np : 0 < N) (hr : r.Prime) (dr : r ∣ N)
    (cop : (ParabolicNorm.indexAt (N/r) r).Coprime 3) (f : Functions N)
    (allowed : Allowed (openDivisor np.ne') 3 f)
    (support : ∀ n > 0, ¬r ∣ n → rationalFourierPattern 3 N f n = 0) :
    ∃ v : Functions (N/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd np dr) hr.pos).ne') 3 v ∧
      (∀ n, rationalFourierPattern 3 (N/r) v n = rationalFourierPattern 3 N f (n*r)) ∧
      Splits (openDivisor np.ne') 3 (f-pull N r v) := by
  let mp := Nat.div_pos (Nat.le_of_dvd np dr) hr.pos
  have raw {L M : ℕ} (eqn : L = r*M) (lp : 0 < L) (mp : 0 < M) (co : (ParabolicNorm.indexAt M r).Coprime 3)
      (f : Functions L) (allow : Allowed (openDivisor lp.ne') 3 f)
      (supp : ∀ n > 0, ¬r ∣ n → rationalFourierPattern 3 L f n = 0) :
      ∃ v : Functions M, Allowed (openDivisor mp.ne') 3 v ∧
        ∀ n, rationalFourierPattern 3 M v n = rationalFourierPattern 3 L f (n*r) := by
    subst L
    obtain ⟨v,hv,ev,_⟩ := ParabolicNorm.descend_cubic_pattern mp hr co f allow supp
    exact ⟨v,hv,ev⟩
  obtain ⟨v,hv,ev⟩ := raw (Nat.mul_div_cancel' dr).symm np mp cop f allowed support
  let g := f-pull N r v
  have ga : Allowed (openDivisor np.ne') 3 g := by
    obtain ⟨D,df⟩ := allowed
    obtain ⟨E,dv⟩ := hv
    refine ⟨D-Degeneracy.pullDivisor mp.ne' np.ne' hr.ne_zero (dvd_of_eq (Nat.mul_div_cancel' dr)) E,?_⟩
    change openDivisor np.ne' (f-pull N r v) = _
    rw [map_sub,Degeneracy.pull_principal_quotient np.ne' hr.ne_zero dr,df,dv,map_nsmul,nsmul_sub]
  have zero : rationalFourierPattern 3 N g = 0 := by
    funext n
    change rationalFourierPattern 3 N (f-pull N r v) n = 0
    rw [map_sub,Pi.sub_apply,rationalFourierPattern_pull hr dr,patternB]
    by_cases d : r ∣ n
    · rw [if_pos d,ev,Nat.div_mul_cancel d,sub_self]
    · rw [if_neg d,sub_zero]
      exact support n (Nat.pos_of_ne_zero (fun e ↦ d (e ▸ dvd_zero r))) d
  exact ⟨v,hv,ev,(splits_iff_realized np g ga).mpr (zero ▸ (realized np).zero_mem)⟩

end OggCES.J0.TernaryUnits
