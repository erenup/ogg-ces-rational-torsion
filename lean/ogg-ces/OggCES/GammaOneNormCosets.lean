import OggCES.GammaOneDilationIndex
import OggCES.GammaOneArithmeticDilation

/-! # The coset norm for the degree-p² degeneracy map of X₁ -/

noncomputable section
namespace OggCES.J1.Dilation

open OggCES.J0 CongruenceFourier CongruenceSubgroup
open scoped MatrixGroups

/-- Left cosets index slash translates by inverse representatives. -/
abbrev ShiftCosets (p M : ℕ) := Gamma1 M ⧸ (shiftedGammaOne p M).subgroupOf (Gamma1 M)

theorem shiftCosets_card {p M : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M) :
    Nat.card (ShiftCosets p M) = p^2 := shifted_relIndex hp hm level

@[instance_reducible] def shiftCosetsFintype {p M : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M) :
    Fintype (ShiftCosets p M) :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [shiftCosets_card hp hm level]; positivity))

def normBranch {p M : ℕ} (q : ShiftCosets p M) : tower ≃+* tower :=
  modularSlash q.out.val⁻¹

theorem normBranch_mk {p M : ℕ} {x : tower} (hx : x ∈ slashFixed (shiftedGammaOne p M))
    (g : Gamma1 M) : normBranch (g : ShiftCosets p M) x = modularSlash g.val⁻¹ x := by
  let a := (g : ShiftCosets p M).out
  have cosets : (a : ShiftCosets p M) = g := Quotient.out_eq _
  have sub : a⁻¹*g ∈ (shiftedGammaOne p M).subgroupOf (Gamma1 M) := QuotientGroup.eq.mp cosets
  have mem : (a.val⁻¹ * g.val) ∈ shiftedGammaOne p M := sub
  have eqn : g.val⁻¹ = (a.val⁻¹*g.val)⁻¹*a.val⁻¹ := by group
  change modularSlash a.val⁻¹ x = modularSlash g.val⁻¹ x
  rw [eqn,modularSlash_mul,hx _ ((shiftedGammaOne p M).inv_mem mem)]

theorem normBranch_smul {p M : ℕ} {x : tower} (hx : x ∈ slashFixed (shiftedGammaOne p M))
    (g : Gamma1 M) (q : ShiftCosets p M) :
    normBranch (g • q) x = modularSlash g.val⁻¹ (normBranch q x) := by
  obtain ⟨b,rfl⟩ := Quotient.exists_rep q
  rw [MulAction.Quotient.smul_mk,normBranch_mk hx,normBranch_mk hx]
  change modularSlash (g.val*b.val)⁻¹ x = _
  rw [mul_inv_rev,modularSlash_mul]

/-- The product with one factor for each coset, including multiplicities
when separate cosets give the same function. -/
def cosetNorm {p M : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M) : tower →* tower := by
  let _ := shiftCosetsFintype hp hm level
  exact ∏ q : ShiftCosets p M, (normBranch q).toMonoidHom

theorem cosetNorm_apply {p M : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M) (x : tower) :
    let _ := shiftCosetsFintype hp hm level
    cosetNorm hp hm level x = ∏ q : ShiftCosets p M, normBranch q x := by
  let _ := shiftCosetsFintype hp hm level
  exact MonoidHom.finsetProd_apply _ _ _

theorem cosetNorm_ne_zero {p M : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M)
    {x : tower} (hx : x ≠ 0) : cosetNorm hp hm level x ≠ 0 := by
  let _ := shiftCosetsFintype hp hm level
  rw [cosetNorm_apply]
  exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ (map_ne_zero _).mpr hx

theorem cosetNorm_fixed {p M : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M)
    {x : tower} (hx : x ∈ slashFixed (shiftedGammaOne p M)) :
    cosetNorm hp hm level x ∈ slashFixed (Gamma1 M) := by
  classical
  let _ := shiftCosetsFintype hp hm level
  intro g hg
  let a : Gamma1 M := ⟨g⁻¹,(Gamma1 M).inv_mem hg⟩
  have act (q : ShiftCosets p M) : modularSlash g (normBranch q x) = normBranch (a • q) x := by
    simpa only [a,inv_inv] using (normBranch_smul hx a q).symm
  rw [cosetNorm_apply,map_prod]
  simp only [act]
  exact Equiv.prod_comp (MulAction.toPerm a) (fun q : ShiftCosets p M ↦ normBranch q x)

theorem cosetNorm_of_fixed {p M : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M)
    {x : tower} (hx : x ∈ slashFixed (Gamma1 M)) : cosetNorm hp hm level x = x^(p^2) := by
  let _ := shiftCosetsFintype hp hm level
  have branch (q : ShiftCosets p M) : normBranch q x = x := hx _ ((Gamma1 M).inv_mem q.out.property)
  have card : Fintype.card (ShiftCosets p M) = p^2 := by
    rw [← Nat.card_eq_fintype_card,shiftCosets_card hp hm level]
  rw [cosetNorm_apply]
  simp [branch,card]

end OggCES.J1.Dilation

