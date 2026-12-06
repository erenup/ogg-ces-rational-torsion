import OggCES.CDTIharaAmalgam

/-! # Dilation and translation in Γ₁(pM) when p divides M -/

namespace OggCES.J1.Dilation

open Matrix ModularGroup CongruenceSubgroup OggCES.J0
open scoped MatrixGroups

/-- The integral conjugate of Γ₁(rM) by diag(r,1). -/
def shiftedGammaOne (r M : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {h | ∃ g ∈ Gamma1 (r*M), DilationRel r g h}
  one_mem' := ⟨1, (Gamma1 _).one_mem, by simp [DilationRel]⟩
  mul_mem' := by
    rintro h k ⟨g,hg,gr⟩ ⟨j,hj,jr⟩
    exact ⟨g*j, (Gamma1 _).mul_mem hg hj, CDT.Ihara.dilation_relation_mul gr jr⟩
  inv_mem' := by
    rintro h ⟨g,hg,gr⟩
    exact ⟨g⁻¹, (Gamma1 _).inv_mem hg, CDT.Ihara.dilation_relation_inv gr⟩

theorem gammaOne_entries {M : ℕ} {g : SL(2, ℤ)} : g ∈ Gamma1 M ↔
    (M : ℤ) ∣ g 0 0 - 1 ∧ (M : ℤ) ∣ g 1 1 - 1 ∧ (M : ℤ) ∣ g 1 0 := by
  simp only [Gamma1_mem, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one,
    sub_eq_zero]

theorem shifted_entries {r M : ℕ} (hr : 0 < r) (h : SL(2, ℤ)) : h ∈ shiftedGammaOne r M ↔
    ((r : ℤ)*M) ∣ h 0 0 - 1 ∧ ((r : ℤ)*M) ∣ h 1 1 - 1 ∧
      (M : ℤ) ∣ h 1 0 ∧ (r : ℤ) ∣ h 0 1 := by
  constructor
  · rintro ⟨g,hg,rel⟩
    have lower := (mem_descentSubgroup_iff_lift (M := M) hr.ne' h).mpr
      ⟨g,Gamma1_in_Gamma0 _ hg,rel⟩
    obtain ⟨a,d,_⟩ := gammaOne_entries.mp hg
    rw [Nat.cast_mul] at a d
    exact ⟨rel.1.symm ▸ a, rel.2.2.2.symm ▸ d,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp lower.1), _, rel.2.1⟩
  · rintro ⟨a,d,c,b⟩
    have lower : h ∈ descentSubgroup M r := ⟨Gamma0_mem.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr c),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr b⟩
    obtain ⟨g,hg,rel⟩ := (mem_descentSubgroup_iff_lift hr.ne' h).mp lower
    refine ⟨g,gammaOne_entries.mpr ⟨?_,?_,?_⟩,rel⟩
    · simpa only [Nat.cast_mul, ← rel.1] using a
    · simpa only [Nat.cast_mul, ← rel.2.2.2] using d
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)

theorem shifted_le {r M : ℕ} (hr : 0 < r) : shiftedGammaOne r M ≤ Gamma1 M := by
  intro h hh
  obtain ⟨a,d,c,_⟩ := (shifted_entries hr h).mp hh
  exact gammaOne_entries.mpr ⟨(dvd_mul_left _ _).trans a, (dvd_mul_left _ _).trans d,c⟩

theorem principal_le_shifted {r M : ℕ} (hr : 0 < r) : Gamma (r*M) ≤ shiftedGammaOne r M := by
  intro h hh
  obtain ⟨a,b,c,d⟩ := Gamma_mem.mp hh
  have toDiv (v : ℤ) (u : (v : ZMod (r*M)) = 1) : ((r:ℤ)*M) ∣ v-1 := by
    rw [← Nat.cast_mul, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [u]
  have toZero (v : ℤ) (u : (v : ZMod (r*M)) = 0) : ((r:ℤ)*M) ∣ v := by
    simpa only [Nat.cast_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp u
  exact (shifted_entries hr h).mpr ⟨toDiv _ a,toDiv _ d,
    (dvd_mul_left _ _).trans (toZero _ c),(dvd_mul_right _ _).trans (toZero _ b)⟩

private def lowerTranslation (x : ℤ) : SL(2,ℤ) :=
  ⟨!![1,0;x,1], by simp⟩

/-- Translation and the shifted upper-level subgroup generate Γ₁(M), including
when M=p^(a-1) with a≥2. The integral calculation only needs p to divide M. -/
theorem generated_by_translation {p M : ℕ} (hp : 0 < p) (level : p ∣ M) :
    Subgroup.closure (insert T (shiftedGammaOne p M : Set SL(2,ℤ))) = Gamma1 M := by
  let H := Subgroup.closure (insert T (shiftedGammaOne p M : Set SL(2,ℤ)))
  have hT : T ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have incl {g : SL(2,ℤ)} (hg : g ∈ shiftedGammaOne p M) : g ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ hg)
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (rfl | hg)
    · apply gammaOne_entries.mpr
      simp [T]
    · exact shifted_le hp hg
  · intro g hg
    change g ∈ H
    obtain ⟨⟨a,ha⟩,_,⟨c,hc⟩⟩ := gammaOne_entries.mp hg
    have ga : g 0 0 = 1+(M:ℤ)*a := by omega
    have pd : (p:ℤ) ∣ (M:ℤ) := by exact_mod_cast level
    obtain ⟨t,ht⟩ := pd
    let L := lowerTranslation ((M:ℤ)*a)
    have hL : L ∈ H := by
      apply incl
      apply (shifted_entries hp L).mpr
      change _ ∣ (1:ℤ)-1 ∧ _ ∣ (1:ℤ)-1 ∧ (M:ℤ) ∣ (M:ℤ)*a ∧ _ ∣ (0:ℤ)
      simp
    let v := T*L*T⁻¹
    have hv : v ∈ H := H.mul_mem (H.mul_mem hT hL) (H.inv_mem hT)
    let k := -(g 0 1)
    let w := v⁻¹*g*T^k
    have detg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
      (Matrix.det_fin_two g.val).symm.trans g.property
    have inverseWord : v⁻¹ = T*L⁻¹*T⁻¹ := by
      dsimp [v]
      group
    have lowerInv : (L⁻¹).val = !![1,0;-((M:ℤ)*a),1] := by
      rw [SpecialLinearGroup.SL2_inv_expl]
      rfl
    have inverseMatrix : (v⁻¹).val = !![1-(M:ℤ)*a,(M:ℤ)*a;-((M:ℤ)*a),1+(M:ℤ)*a] := by
      rw [inverseWord]
      change T.val * (L⁻¹).val * (T⁻¹ : SL(2,ℤ)).val = _
      rw [coe_T, coe_T_inv, lowerInv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [ga,hc] at detg
    have form : w.val =
        !![1+(M:ℤ)*a*((M:ℤ)*(c-a)), (M:ℤ)*a*(g 1 1-g 0 1*((M:ℤ)*(c-a)+1));
           (M:ℤ)*((1+(M:ℤ)*a)*(c-a)), 1-(M:ℤ)*a*g 0 1*((M:ℤ)*(c-a))] := by
      change (v⁻¹).val * g.val * (T^k).val = _
      rw [inverseMatrix, coe_T_zpow]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [k, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ga, hc] <;>
        first | ring1 | linear_combination detg
    have hw : w ∈ H := by
      apply incl
      apply (shifted_entries hp w).mpr
      rw [form]
      refine ⟨⟨t*a*(c-a),?_⟩,⟨-(t*a*g 0 1*(c-a)),?_⟩,⟨_,rfl⟩,
        ⟨t*a*(g 1 1-g 0 1*((M:ℤ)*(c-a)+1)),?_⟩⟩ <;> simp [ht] <;> ring
    have residual : v⁻¹*g ∈ H := (H.mul_mem_cancel_right (H.zpow_mem hT k)).mp hw
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using H.mul_mem hv residual

end OggCES.J1.Dilation

