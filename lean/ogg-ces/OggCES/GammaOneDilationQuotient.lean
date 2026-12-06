import OggCES.GammaOneDilationGroup
import OggCES.PrimePowerCongruenceLift
import OggCES.DyadicDeterminantEta
import Mathlib.GroupTheory.PGroup

/-! # The principal quotient and determinant lifts in prime-power Γ₁ descent -/

noncomputable section
namespace OggCES.J1.Dilation
open Matrix ModularGroup CongruenceSubgroup OggCES.J0 CongruenceFourier DyadicCohomology
open scoped MatrixGroups
attribute [local instance] Gamma_normal

/-- Taking powers of a translation modulo p puts a Γ₁(M) matrix in the
principal filtration whenever p divides M. -/
theorem gammaOne_power_principal {p M : ℕ} (div : p ∣ M) {g : SL(2,ℤ)}
    (hg : g ∈ Gamma1 M) (k : ℕ) : g ^ (p^k) ∈ Gamma (p^k) := by
  obtain ⟨a,d,c⟩ := gammaOne_entries.mp hg
  have pp : (p:ℤ) ∣ (M:ℤ) := by exact_mod_cast div
  obtain ⟨aa,dd,cc⟩ := (Gamma1_mem p g).mp
    (gammaOne_entries.mpr ⟨pp.trans a,pp.trans d,pp.trans c⟩)
  have eqn : reduceSL p g = reduceSL p (T ^ (g 0 1)) := by
    ext i j
    change (g i j : ZMod p) = (((T ^ (g 0 1) : SL(2,ℤ)).val i j : ℤ) : ZMod p)
    rw [coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [aa,dd,cc]
  have trans : (T^(g 0 1)) ^ p ∈ Gamma p := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
    simpa only [Int.natAbs_natCast] using
      (ModularGroup_T_pow_mem_Gamma (p:ℤ) (g 0 1 * (p:ℤ)) (dvd_mul_left _ _))
  apply CubicDescent.pow_mem_principal_pow _ k
  change reduceSL p (g^p) = 1
  rw [map_pow,eqn,← map_pow]
  exact Gamma_mem'.mp trans

/-- In particular this gives the p-group in the prime-power level descent lemma. -/
theorem principal_quotient_isPGroup {p M : ℕ} (div : p ∣ M) (k : ℕ) :
    IsPGroup p (Gamma1 M ⧸ (Gamma (p^k)).subgroupOf (Gamma1 M)) := by
  refine isPGroup_iff_pow_pow_eq_one.mpr fun q ↦ QuotientGroup.induction_on q fun g ↦ ⟨k,?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact gammaOne_power_principal div g.property k

theorem determinant_gammaOne {n M : ℕ} (level : M ∣ n) {d : (ZMod n)ˣ} {g h : SL(2,ℤ)}
    (rel : determinantConjugate d g h) : g ∈ Gamma1 M ↔ h ∈ Gamma1 M := by
  obtain ⟨a,_,c,e⟩ := det_relation_map level rel
  rw [Gamma1_mem,Gamma1_mem,a,e,c,Units.mul_right_eq_zero]

theorem determinant_shifted {n r M : ℕ} (hr : 0 < r) (level : r*M ∣ n) {d : (ZMod n)ˣ}
    {g h : SL(2,ℤ)} (rel : determinantConjugate d g h) :
    g ∈ shiftedGammaOne r M ↔ h ∈ shiftedGammaOne r M := by
  have shape (v : SL(2,ℤ)) : v ∈ shiftedGammaOne r M ↔
      (v 0 0 : ZMod (r*M)) = 1 ∧ (v 1 1 : ZMod (r*M)) = 1 ∧
      (v 1 0 : ZMod M) = 0 ∧ (v 0 1 : ZMod r) = 0 := by
    rw [shifted_entries hr v, ← Nat.cast_mul]
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero]
  obtain ⟨a,_,_,e⟩ := det_relation_map level rel
  obtain ⟨_,_,c,_⟩ := det_relation_map ((dvd_mul_left M r).trans level) rel
  obtain ⟨_,b,_,_⟩ := det_relation_map ((dvd_mul_right r M).trans level) rel
  rw [shape,shape,a,e,c,← b,Units.mul_right_eq_zero,Units.mul_right_eq_zero]

/-- Every finite-level determinant conjugate has integral representatives in
the corresponding Γ₁(M) subgroup and in its shifted subgroup. -/
theorem exists_determinant_lift_preserving_groups {n r M : ℕ} (hn : 0 < n) (hr : 0 < r)
    (level : r*M ∣ n) (d : (ZMod n)ˣ) (g : SL(2,ℤ)) :
    ∃ h : SL(2,ℤ), determinantConjugate d g h ∧
      (g ∈ Gamma1 M ↔ h ∈ Gamma1 M) ∧ (g ∈ shiftedGammaOne r M ↔ h ∈ shiftedGammaOne r M) := by
  obtain ⟨h,rel⟩ := exists_determinant_lift hn.ne' d g
  exact ⟨h,rel,determinant_gammaOne ((dvd_mul_left M r).trans level) rel,determinant_shifted hr level rel⟩

end OggCES.J1.Dilation

