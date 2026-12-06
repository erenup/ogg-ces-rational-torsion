/-
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The congruence groups in prime descent

Write the original level as `r * M`. Conjugation by diag(r,1) identifies
Γ₀(rM) with the subgroup of Γ₀(M) whose upper-right entry vanishes mod r.
For prime r this subgroup together with translation generates Γ₀(M).
These are the modular group calculations in Step 0 of Lemma D.
-/

section

namespace OggCES.J0

open Matrix CongruenceSubgroup
open scoped MatrixGroups

/-- The subgroup Γ₀(M) ∩ Γ⁰(r), in the ambient integral modular group. -/
def descentSubgroup (M r : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {g | g ∈ Gamma0 M ∧ (g 0 1 : ZMod r) = 0}
  one_mem' := ⟨(Gamma0 M).one_mem, by simp⟩
  mul_mem' {g h} hg hh := by
    refine ⟨(Gamma0 M).mul_mem hg.1 hh.1, ?_⟩
    have e := (Matrix.two_mul_expl g.val h.val).2.1
    change (((g.val * h.val) 0 1 : ℤ) : ZMod r) = 0
    simp [e, hg.2, hh.2]
  inv_mem' {g} hg := by
    refine ⟨(Gamma0 M).inv_mem hg.1, ?_⟩
    simpa [SpecialLinearGroup.SL2_inv_expl] using hg.2

/-- Entrywise version of h = diag(r,1) g diag(r,1)⁻¹, without denominators. -/
def DilationRel (r : ℕ) (g h : SL(2, ℤ)) : Prop :=
  h 0 0 = g 0 0 ∧ h 0 1 = r * g 0 1 ∧ g 1 0 = r * h 1 0 ∧ h 1 1 = g 1 1

private theorem lowerLeft_dvd {N : ℕ} {g : SL(2, ℤ)} :
    g ∈ Gamma0 N ↔ (N : ℤ) ∣ g 1 0 :=
  Gamma0_mem.trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)

/-- Every matrix in the higher-level group has an integral conjugate of the
specified shape, which is unique. -/
theorem dilation_existsUnique {M r : ℕ} (hr : 0 < r) (g : SL(2, ℤ)) (hg : g ∈ Gamma0 (r*M)) :
    ∃! h : SL(2, ℤ), h ∈ descentSubgroup M r ∧ DilationRel r g h := by
  obtain ⟨k, hk⟩ := lowerLeft_dvd.mp hg
  push_cast at hk
  let h : SL(2, ℤ) := ⟨!![g 0 0, (r : ℤ)*g 0 1; (M : ℤ)*k, g 1 1], by
    rw [Matrix.det_fin_two_of]
    have hdet := g.property
    rw [Matrix.det_fin_two, hk] at hdet
    linear_combination hdet⟩
  have hrel : DilationRel r g h := ⟨rfl, rfl, by simpa [h, mul_assoc] using hk, rfl⟩
  refine ⟨h, ⟨⟨lowerLeft_dvd.mpr ⟨k, rfl⟩, ?_⟩, hrel⟩, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    exact ⟨_, rfl⟩
  · rintro a ⟨_, ha, hb, hc, hd⟩
    have he : a 1 0 = h 1 0 :=
      mul_left_cancel₀ (show (r : ℤ) ≠ 0 by exact_mod_cast hr.ne') (hc.symm.trans hrel.2.2.1)
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact he | exact hd

/-- The whole lower-level subgroup is obtained by conjugation. -/
theorem mem_descentSubgroup_iff_lift {M r : ℕ} (hr : r ≠ 0) (h : SL(2, ℤ)) :
    h ∈ descentSubgroup M r ↔ ∃ g ∈ Gamma0 (r*M), DilationRel r g h := by
  constructor
  · rintro ⟨hc, hb⟩
    obtain ⟨b, he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hb
    obtain ⟨k, hk⟩ := lowerLeft_dvd.mp hc
    let g : SL(2, ℤ) := ⟨!![h 0 0,b; (r : ℤ)*h 1 0,h 1 1], by
      rw [Matrix.det_fin_two_of]
      have hdet := h.property
      rw [Matrix.det_fin_two, he] at hdet
      linear_combination hdet⟩
    refine ⟨g, lowerLeft_dvd.mpr ⟨k, ?_⟩, rfl, he, rfl, rfl⟩
    change (r : ℤ)*h 1 0 = _
    simp [hk, mul_assoc]
  · rintro ⟨g, hg, _, hb, hc, _⟩
    obtain ⟨k, hk⟩ := lowerLeft_dvd.mp hg
    push_cast at hk
    refine ⟨lowerLeft_dvd.mpr ⟨k, ?_⟩, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨_, hb⟩⟩
    apply mul_left_cancel₀ (show (r : ℤ) ≠ 0 by exact_mod_cast hr)
    rw [← hc, hk, mul_assoc]

private def lowerShear (c : ℤ) : SL(2, ℤ) :=
  ⟨!![1,0;c,1], by simp⟩

private theorem T_mem_gamma0 (M : ℕ) : ModularGroup.T ∈ Gamma0 M := by
  apply Gamma0_mem.mpr
  change ((0 : ℤ) : ZMod M) = 0
  exact Int.cast_zero

/-- For every prime r, even when r² divides the original level, translation
and Γ₀(M) ∩ Γ⁰(r) generate all of Γ₀(M). -/
theorem gamma0_generated_by_translation (M r : ℕ) (hr : r.Prime) :
    Subgroup.closure (insert ModularGroup.T (descentSubgroup M r : Set SL(2, ℤ))) = Gamma0 M := by
  let H := Subgroup.closure (insert ModularGroup.T (descentSubgroup M r : Set SL(2, ℤ)))
  let _ : Fact r.Prime := ⟨hr⟩
  have hT : ModularGroup.T ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have inH {g : SL(2, ℤ)} (hg : g ∈ descentSubgroup M r) : g ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ hg)
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (rfl | hg)
    · exact T_mem_gamma0 _
    · exact hg.1
  · intro g hg
    have firstUnit (a : SL(2, ℤ)) (ha : a ∈ Gamma0 M) (h00 : (a 0 0 : ZMod r) ≠ 0) : a ∈ H := by
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (-(a 0 1 : ZMod r) / (a 0 0 : ZMod r))
      have hpow := (Gamma0 M).zpow_mem (T_mem_gamma0 M) k
      have hz : ((a * ModularGroup.T ^ k) 0 1 : ZMod r) = 0 := by
        change (((a.val * (ModularGroup.T ^ k : SL(2, ℤ)).val) 0 1 : ℤ) : ZMod r) = 0
        rw [ModularGroup.coe_T_zpow, Matrix.two_mul_expl _ _ |>.2.1]
        simp [hk, h00, mul_div_cancel₀]
      exact (H.mul_mem_cancel_right (H.zpow_mem hT k)).mp
        (inH ⟨(Gamma0 M).mul_mem ha hpow, hz⟩)
    by_cases h00 : (g 0 0 : ZMod r) = 0
    · let l := lowerShear (g 1 0)
      have hl : l ∈ descentSubgroup M r := ⟨hg, by simp [l, lowerShear]⟩
      apply (H.mul_mem_cancel_right (inH hl)).mp
      apply firstUnit _ ((Gamma0 M).mul_mem hg hl.1)
      have detEq : (g 0 0 : ZMod r) * g 1 1 - g 0 1 * g 1 0 = 1 := by
        simpa using congrArg (Int.cast (R := ZMod r)) ((Matrix.det_fin_two g.val).symm.trans g.property)
      change (((g.val * l.val) 0 0 : ℤ) : ZMod r) ≠ 0
      rw [(Matrix.two_mul_expl _ _).1]
      simp [l, lowerShear, h00] at detEq ⊢
      constructor <;> intro h <;> simp [h] at detEq
    · exact firstUnit g hg h00

end OggCES.J0
