import OggCES.GammaOneYangLeadingTerm
import OggCES.EtaCusps

/-! # Scaling the Bernoulli numerator in the cusp splitting matrix -/

namespace OggCES.J1.Yang

open OggCES.J0
open scoped MatrixGroups

theorem split_denominator {N : ℕ} {g : SL(2,ℤ)} (s : CuspSplit N g) :
    s.a = N.gcd (g 1 0).natAbs := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact ⟨s.k,s.ak.symm⟩
    · rw [s.a_eq]
      exact Nat.gcd_dvd_right _ _
  · rw [s.a_eq,Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)) (Nat.gcd_dvd_right _ _)

private theorem bernoulliNumerator_scale (N r k : ℕ) :
    bernoulliNumerator (k*N) (k*r) = (k:ℤ)^2*bernoulliNumerator N r := by
  unfold bernoulliNumerator
  push_cast
  ring

/-- After the change of parameter the characteristic reduces modulo the
denominator of the cusp, and the Bernoulli numerator scales by k². -/
theorem bernoulliNumerator_at_split {N : ℕ} {g : SL(2,ℤ)} (s : CuspSplit N g) (i : ℕ) :
    bernoulliNumerator N (((i:ℤ)*s.h 0 0)%(N:ℤ)).toNat =
      (s.k:ℤ)^2 * bernoulliNumerator s.a (((i:ℤ)*g 0 0)%(s.a:ℤ)).toNat := by
  have ap : (0:ℤ)<s.a := by exact_mod_cast s.apos
  have kp : (0:ℤ)<s.k := by exact_mod_cast s.kpos
  have Nval : (s.k:ℤ)*s.a = N := by exact_mod_cast (Nat.mul_comm s.k s.a).trans s.ak
  have x : s.h 0 0 = (s.k:ℤ)*g 0 0 := by
    apply mul_right_cancel₀ ap.ne'
    rw [← s.x0,← Nval]
    ring
  have mod : ((i:ℤ)*s.h 0 0)%(N:ℤ) = (s.k:ℤ)*(((i:ℤ)*g 0 0)%(s.a:ℤ)) := by
    rw [x,← Nval,show (i:ℤ)*((s.k:ℤ)*g 0 0) = (s.k:ℤ)*((i:ℤ)*g 0 0) by ring]
    exact Int.mul_emod_mul_of_pos _ _ kp
  have scaled : (((i:ℤ)*s.h 0 0)%(N:ℤ)).toNat =
      s.k*(((i:ℤ)*g 0 0)%(s.a:ℤ)).toNat := by
    rw [mod,Int.toNat_mul kp.le (Int.emod_nonneg _ ap.ne'),Int.toNat_natCast]
  rw [scaled]
  exact (congrArg (fun n ↦ bernoulliNumerator n (s.k*(((i:ℤ)*g 0 0)%(s.a:ℤ)).toNat))
    (s.ak.symm.trans (Nat.mul_comm _ _))).trans (bernoulliNumerator_scale _ _ _)

end OggCES.J1.Yang

