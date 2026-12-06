import Definitions.Def_CohCarrier_Fricke
import Definitions.Def_ModularCurve_XH
import OggCES.GammaOneDilationIndex
import Theorems.Thm_CongruenceSubgroup_two_mul_index_gamma1_sup_zpowers_neg_one

/-! # The index of the ordinary level inclusion at a prime dividing the level -/

noncomputable section

namespace OggCES.J1.Dilation

open CongruenceSubgroup Matrix CohCarrier
open scoped MatrixGroups

/-- The Fricke involution at level M exchanges the usual level subgroup and the subgroup
in the divided coordinate. In particular the two relative indices agree. -/
theorem ordinary_relIndex {p M : ℕ} [NeZero M] (hp : 0 < p) (level : p ∣ M) :
    (Gamma1 (p*M)).relIndex (Gamma1 M) = p^2 := by
  let e := MulEquiv.subgroupCongr (ModularCurve.GammaH_bot M).symm
  let W : Gamma1 M ≃* Gamma1 M := (e.trans (frickeEquiv M ⊥)).trans e.symm
  let high := (Gamma1 (p*M)).subgroupOf (Gamma1 M)
  let shift := (shiftedGammaOne p M).subgroupOf (Gamma1 M)
  have sub : shift.comap W.toMonoidHom = high := by
    ext g
    have c := (gammaOne_entries.mp g.property).2.2
    change frickeMat M g.val c ∈ shiftedGammaOne p M ↔ g.val ∈ Gamma1 (p*M)
    rw [shifted_entries hp, gammaOne_entries]
    simp only [frickeMat_apply_00, frickeMat_apply_01, frickeMat_apply_10, frickeMat_apply_11,
      Nat.cast_mul, dvd_neg, dvd_mul_right, true_and]
    have div : (p : ℤ) ∣ g.val 1 0 / M ↔ (p : ℤ)*M ∣ g.val 1 0 := by
      obtain ⟨b, hb⟩ := c
      rw [hb, Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne M)]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by ring⟩
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne M : (M : ℤ) ≠ 0)
        calc
          _ = (p : ℤ)*M*k := hk
          _ = _ := by ring
    rw [div]
    tauto
  change high.index = p^2
  rw [← sub, shift.index_comap_of_surjective W.surjective]
  exact shifted_relIndex hp (NeZero.pos M) level

/-- Scaling the level by p scales its projective index by p² when p divides M and M ≥ 3. -/
theorem projective_index_multiply {p M : ℕ} [NeZero M] [NeZero (p*M)] (hp : 0 < p)
    (level : p ∣ M) (large : 3 ≤ M) :
    (Gamma1 (p*M) ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))).index =
      p^2 * (Gamma1 M ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))).index := by
  have hl : 3 ≤ p*M := large.trans (Nat.le_mul_of_pos_left _ hp)
  have incl : Gamma1 (p*M) ≤ Gamma1 M := ModularCurve.Gamma1_le_of_dvd (dvd_mul_left M p)
  have idx := Subgroup.relIndex_mul_index incl
  rw [ordinary_relIndex hp level] at idx
  have lo := two_mul_index_gamma1_sup_zpowers_neg_one M large
  have hi := two_mul_index_gamma1_sup_zpowers_neg_one (p*M) hl
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [hi, mul_left_comm 2, lo, idx]

end OggCES.J1.Dilation
