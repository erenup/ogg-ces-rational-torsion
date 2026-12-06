import OggCES.GammaOneNormReciprocity
import OggCES.ParabolicPowerClass

/-! # The Kummer class of the rational degeneracy norm -/

noncomputable section
namespace OggCES.J1.Dilation

open CongruenceSubgroup ModularCurve ModularGroup OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open scoped MatrixGroups

/-- The weight-zero modular action on tower units modulo n-th powers. -/
@[instance_reducible] private def classAction (n : ℕ) : MulAction SL(2,ℤ) (Units.ModPow tower n) where
  smul g := Units.ModPow.map (modularGroupAction g).toMonoidHom n
  one_smul c := QuotientGroup.induction_on c fun u ↦ by
    change (↑(Units.map (modularGroupAction 1).toMonoidHom u) : Units.ModPow tower n) = u
    rw [map_one]
    rfl
  mul_smul g h c := QuotientGroup.induction_on c fun u ↦ by
    change (↑(Units.map (modularGroupAction (g*h)).toMonoidHom u) : Units.ModPow tower n) =
      ↑(Units.map (modularGroupAction g).toMonoidHom (Units.map (modularGroupAction h).toMonoidHom u))
    rw [map_mul]
    rfl

/-- One translation radical makes the power class invariant under Γ₁(M). -/
theorem shifted_power_class_fixed {p M n : ℕ} (hp : 0 < p) (level : p ∣ M) (hn : 0 < n)
    (x : towerˣ) (fixed : x.val ∈ slashFixed (shiftedGammaOne p M))
    (trans : ∃ b : tower, b^n = modularGroupAction T x.val / x.val) :
    ∀ g ∈ Gamma1 M, (↑(Units.map (modularSlash g).toMonoidHom x) : Units.ModPow tower n) = x := by
  let _ := classAction n
  have all : Gamma1 M ≤ MulAction.stabilizer SL(2,ℤ) (x : Units.ModPow tower n) := by
    rw [← generated_by_translation hp level,Subgroup.closure_le]
    rintro g (rfl | hg)
    · obtain ⟨b,pow⟩ := trans
      have nz : b ≠ 0 := by
        rintro rfl
        rw [zero_pow hn.ne'] at pow
        exact div_ne_zero ((map_ne_zero _).mpr x.ne_zero) x.ne_zero pow.symm
      apply Units.ModPow.mk_eq_mk_iff.mpr
      refine ⟨Units.mk0 b nz,Units.ext ?_⟩
      change modularGroupAction T x.val = x.val*b^n
      exact ((div_eq_iff x.ne_zero).mp pow.symm).trans (mul_comm _ _)
    · exact congrArg (fun u : towerˣ ↦ (u : Units.ModPow tower n))
        (show Units.map (modularGroupAction g).toMonoidHom x = x from
          Units.ext (fixed g⁻¹ ((shiftedGammaOne p M).inv_mem hg)))
  intro g hg
  have e := all ((Gamma1 M).inv_mem hg)
  change (↑(Units.map (modularSlash g⁻¹⁻¹).toMonoidHom x) : Units.ModPow tower n) = x at e
  simpa only [inv_inv] using e

theorem cosetNorm_power_class {p M n : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M) (hn : 0 < n)
    (x : towerˣ) (fixed : x.val ∈ slashFixed (shiftedGammaOne p M))
    (trans : ∃ b : tower, b^n = modularGroupAction T x.val / x.val) :
    (↑(Units.map (cosetNorm hp hm level) x) : Units.ModPow tower n) = (x : Units.ModPow tower n)^(p^2) := by
  classical
  let _ := shiftCosetsFintype hp hm level
  let b (q : ShiftCosets p M) := Units.map (normBranch q).toMonoidHom x
  have prod : Units.map (cosetNorm hp hm level) x = ∏ q, b q := by
    apply Units.ext
    change cosetNorm hp hm level x.val = _
    rw [cosetNorm_apply,Units.coe_prod]
    rfl
  let π := QuotientGroup.mk' (powMonoidHom n : towerˣ →* towerˣ).range
  have values (q : ShiftCosets p M) : π (b q) = (x : Units.ModPow tower n) :=
    shifted_power_class_fixed hp level hn x fixed trans q.out.val⁻¹ ((Gamma1 M).inv_mem q.out.property)
  have card : Fintype.card (ShiftCosets p M) = p^2 := by
    rw [← Nat.card_eq_fintype_card,shiftCosets_card hp hm level]
  change π _ = _
  rw [prod,map_prod]
  simp [values,card]

/-- After a Bézout power of the actual lower-level norm is removed, the
remaining factor is an n-th power in the full congruence tower. -/
theorem exists_tower_norm_root {p M n : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M)
    (hn : 0 < n) (cop : p.Coprime n) (x : towerˣ) (fixed : x.val ∈ slashFixed (shiftedGammaOne p M))
    (trans : ∃ b : tower, b^n = modularGroupAction T x.val / x.val) :
    ∃ y : towerˣ, x = (Units.map (cosetNorm hp hm level) x)^((p^2).gcdA n) * y^n := by
  apply Units.ModPow.mk_eq_mk_iff.mp
  rw [QuotientGroup.mk_zpow,cosetNorm_power_class hp hm level hn x fixed trans,
    ParabolicNorm.recover_class (cop.pow_left 2)]

end OggCES.J1.Dilation

