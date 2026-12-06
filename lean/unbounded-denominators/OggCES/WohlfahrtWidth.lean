module

public import OggCES.PlaneFractionModularity
public import Mathlib.GroupTheory.Index

/-! The common period of the cusps in the proof of CDT. The translation is
taken in SL₂(ℤ). For weight-zero functions the central sign acts trivially. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open OggCES.J0 ModularGroup CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups

/-- Order of the image of T modulo the largest normal subgroup contained in H. -/
def cuspWidth (H : Subgroup SL(2,ℤ)) : ℕ :=
  orderOf (QuotientGroup.mk' H.normalCore T)

theorem width_dvd_iff (H : Subgroup SL(2,ℤ)) (n : ℕ) :
    cuspWidth H ∣ n ↔ ∀ g : SL(2,ℤ), g * T^n * g⁻¹ ∈ H := by
  rw [cuspWidth,orderOf_dvd_iff_pow_eq_one,← map_pow,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  rfl

theorem width_pos (H : Subgroup SL(2,ℤ)) [H.FiniteIndex] : 0 < cuspWidth H :=
  orderOf_pos _

theorem width_anti {H K : Subgroup SL(2,ℤ)} (incl : H ≤ K) : cuspWidth K ∣ cuspWidth H :=
  (width_dvd_iff _ _).mpr fun g ↦ incl ((width_dvd_iff _ _).mp dvd_rfl g)

theorem width_inf (H K : Subgroup SL(2,ℤ)) :
    cuspWidth (H ⊓ K) = Nat.lcm (cuspWidth H) (cuspWidth K) := by
  apply Nat.dvd_antisymm
  · apply (width_dvd_iff _ _).mpr
    exact fun g ↦ ⟨(width_dvd_iff _ _).mp (Nat.dvd_lcm_left _ _) g,
      (width_dvd_iff _ _).mp (Nat.dvd_lcm_right _ _) g⟩
  · exact Nat.lcm_dvd (width_anti inf_le_left) (width_anti inf_le_right)

theorem width_principal (n : ℕ) : cuspWidth (Gamma n) = n := by
  apply Nat.dvd_antisymm
  · apply (width_dvd_iff _ _).mpr
    have ht : T^n ∈ Gamma n := by
      simpa using ModularGroup_T_pow_mem_Gamma (n:ℤ) (n:ℤ) dvd_rfl
    exact fun g ↦ (Gamma_normal n).conj_mem _ ht g
  · have ht := (width_dvd_iff (Gamma n) _).mp dvd_rfl 1
    simp only [one_mul,inv_one,mul_one] at ht
    have h := (Gamma_mem.mp ht).2.1
    rw [← zpow_natCast,coe_T_zpow] at h
    have h' : (n:ℤ) ∣ (cuspWidth (Gamma n):ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    exact_mod_cast h'

def stabilizer {S : Type*} (f : ℍ → S) : Subgroup SL(2,ℤ) where
  carrier := {g | ∀ z : ℍ, f (g • z) = f z}
  one_mem' := by simp
  mul_mem' {g h} hg hh z := by rw [mul_smul,hg,hh]
  inv_mem' {g} h z := by simpa using (h (g⁻¹ • z)).symm

theorem periods_iff {S : Type*} (f : ℍ → S) (n : ℕ) :
    cuspWidth (stabilizer f) ∣ n ↔ ∀ (g : SL(2,ℤ)) (z : ℍ), f (g • (T^n • z)) = f (g • z) := by
  rw [width_dvd_iff]
  constructor
  · intro h g z
    simpa only [mul_smul,inv_smul_smul] using h g (g • z)
  · intro h g z
    simpa only [mul_smul,smul_inv_smul] using h g (g⁻¹ • z)

private theorem argument_translate {d : ℕ} {g : SL(2,ℤ)} (s : CuspSplit d g) (n : ℕ) (z : ℍ) :
    s.arg (T^(n*d) • z) = T^(n*s.a^2) • s.arg z := by
  apply UpperHalfPlane.ext
  have hk : (s.k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.kpos.ne'
  have hak : (s.a:ℂ)*s.k = d := by exact_mod_cast s.ak
  rw [← zpow_natCast T (n*d),← zpow_natCast T (n*s.a^2)]
  simp only [coe_T_zpow_smul_eq,CuspSplit.arg,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow]
  field_simp
  rw [← hak]
  ring

/-- Dilation multiplies a common cusp period by at most d in the divisibility order. -/
theorem dilate_width_dvd {S : Type*} (f : ℍ → S) {n d : ℕ} (hd : 0 < d)
    (period : cuspWidth (stabilizer f) ∣ n) :
    cuspWidth (stabilizer (f ∘ dilatePoint d hd)) ∣ n*d := by
  apply (periods_iff _ _).mpr
  intro g z
  obtain ⟨s⟩ := split_nonempty d hd g
  have e (v : ℍ) : dilatePoint d hd (g • v) = s.h • s.arg v :=
    UpperHalfPlane.ext (s.mobius v).1.symm
  simp only [Function.comp_apply,e,argument_translate]
  exact (periods_iff _ _).mp (dvd_trans period (dvd_mul_right _ _)) s.h (s.arg z)

end OggCES.CDT
