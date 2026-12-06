import OggCES.GammaOneNormCosets
import OggCES.GammaOneCharacterExtension
import OggCES.OddTowerRoots

/-! # Detecting the modular character of a radical by its norm -/

noncomputable section
namespace OggCES.J1.Dilation

open CongruenceSubgroup OggCES.J0 CongruenceFourier
open scoped MatrixGroups

private theorem ratio_power {H : Subgroup SL(2,ℤ)} {n : ℕ} (y : towerˣ)
    (fixed : y.val^n ∈ slashFixed H) (g : H) :
    (modularSlash g.val y.val / y.val)^n = 1 := by
  rw [div_pow,← map_pow,fixed _ g.property,div_self (pow_ne_zero _ y.ne_zero)]

/-- The congruence character of a tower radical on the group fixing its power. -/
def radicalCharacter {H : Subgroup SL(2,ℤ)} {n : ℕ} (hn : 0 < n) (y : towerˣ)
    (fixed : y.val^n ∈ slashFixed H) : H →* towerˣ where
  toFun g := Units.mk0 (modularSlash g.val y.val / y.val)
    (div_ne_zero ((map_ne_zero _).mpr y.ne_zero) y.ne_zero)
  map_one' := Units.ext (by change modularSlash 1 y.val / y.val = 1; rw [modularSlash_one,div_self y.ne_zero])
  map_mul' g h := by
    apply Units.ext
    let a := modularSlash g.val y.val / y.val
    have scal : modularSlash h.val a = a := rootOfUnity_fixed hn (ratio_power y fixed g) _ trivial
    have law : modularSlash g.val y.val = a*y.val := (div_mul_cancel₀ _ y.ne_zero).symm
    change modularSlash (g.val*h.val) y.val / y.val = a*(modularSlash h.val y.val / y.val)
    rw [modularSlash_mul,law,map_mul,scal,mul_div_assoc]

/-- Normalized translates of a radical give a function whose n-th power is
the norm and whose multiplier is the p²-th power of the extended character. -/
theorem exists_character_norm {p M n : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M)
    (hn : 0 < n) (y : towerˣ) (ψ : SL(2,ℤ) →* towerˣ) (tors : ∀ g, ψ g ^ n = 1)
    (law : ∀ h : shiftedGammaOne p M, modularSlash h.val y.val = (ψ h.val : tower)*y.val) :
    ∃ W : tower, W ≠ 0 ∧ W^n = cosetNorm hp hm level (y.val^n) ∧
      ∀ g : Gamma1 M, modularSlash g.val W = (ψ g.val : tower)^(p^2)*W := by
  classical
  let _ := shiftCosetsFintype hp hm level
  have card : Fintype.card (ShiftCosets p M) = p^2 := by
    rw [← Nat.card_eq_fintype_card,shiftCosets_card hp hm level]
  have scalar (g : SL(2,ℤ)) : (ψ g : tower)^n = 1 := congrArg Units.val (tors g)
  have scalarFixed (g a : SL(2,ℤ)) : modularSlash a (ψ g : tower) = (ψ g : tower) :=
    rootOfUnity_fixed hn (scalar g) _ trivial
  let F (g : SL(2,ℤ)) := modularSlash g⁻¹ y.val / (ψ g⁻¹ : tower)
  have product (a b : SL(2,ℤ)) :
      F (a*b) = modularSlash a⁻¹ (F b) / (ψ a⁻¹ : tower) := by
    simp only [F,mul_inv_rev,modularSlash_mul,map_mul,Units.val_mul,map_div₀,scalarFixed,div_div]
  have onH (h : SL(2,ℤ)) (mem : h ∈ shiftedGammaOne p M) : F h = y.val := by
    change modularSlash h⁻¹ y.val / (ψ h⁻¹ : tower) = y.val
    rw [law ⟨h⁻¹,(shiftedGammaOne p M).inv_mem mem⟩]
    exact mul_div_cancel_left₀ _ (ψ h⁻¹).ne_zero
  have same {a b : Gamma1 M} (eqn : (a : ShiftCosets p M) = b) : F a.val = F b.val := by
    have mem : a⁻¹*b ∈ (shiftedGammaOne p M).subgroupOf (Gamma1 M) := QuotientGroup.eq.mp eqn
    calc
      F a.val = F (a.val*(a.val⁻¹*b.val)) := (product _ _).trans (by rw [onH (a.val⁻¹*b.val) mem]) |>.symm
      _ = F b.val := by rw [mul_inv_cancel_left]
  let B (q : ShiftCosets p M) := F q.out.val
  have move (g : Gamma1 M) (q : ShiftCosets p M) :
      B (g • q) = modularSlash g.val⁻¹ (B q) / (ψ g.val⁻¹ : tower) := by
    have eqn : (((g*q.out : Gamma1 M) : ShiftCosets p M)) = g • q := by
      exact (MulAction.Quotient.smul_mk ((shiftedGammaOne p M).subgroupOf (Gamma1 M)) g q.out).symm.trans
        (congrArg (fun z : ShiftCosets p M ↦ g • z) (Quotient.out_eq q))
    exact (same ((Quotient.out_eq _).trans eqn.symm)).trans (product g.val q.out.val)
  let W := ∏ q : ShiftCosets p M, B q
  have nz : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦
    div_ne_zero ((map_ne_zero _).mpr y.ne_zero) (ψ q.out.val⁻¹).ne_zero
  have power (q : ShiftCosets p M) : B q ^ n = normBranch q (y.val^n) := by
    change (modularSlash q.out.val⁻¹ y.val / _)^n = modularSlash q.out.val⁻¹ (y.val^n)
    rw [div_pow,scalar,div_one,map_pow]
  refine ⟨W,nz,?_,?_⟩
  · change (∏ q : ShiftCosets p M, B q)^n = _
    rw [← Finset.prod_pow,cosetNorm_apply]
    exact Finset.prod_congr rfl fun q _ ↦ power q
  · intro h
    let g : Gamma1 M := h⁻¹
    have perm : (∏ q : ShiftCosets p M, B (g • q)) = W :=
      Equiv.prod_comp (MulAction.toPerm g) B
    simp only [move,Finset.prod_div_distrib,← map_prod,Finset.prod_const,Finset.card_univ,card] at perm
    have e := (div_eq_iff (pow_ne_zero _ (ψ g.val⁻¹).ne_zero)).mp perm
    change modularSlash g.val⁻¹ W = W * (ψ g.val⁻¹ : tower)^(p^2) at e
    simpa only [g,Subgroup.coe_inv,inv_inv,mul_comm W] using e

/-- At a p-power level and for p coprime to n, a tower n-th root is fixed
by the shifted upper subgroup if its power is fixed there and its norm
has an n-th root fixed by the lower group. -/
theorem fixed_radical_of_norm_power {p M n : ℕ} [Fact p.Prime] (hm : 0 < M) (level : p ∣ M)
    {k : ℕ} (pk : p*M = p^(k+1)) (hn : 0 < n) (cop : p.Coprime n) (y : towerˣ)
    (fixed : y.val^n ∈ slashFixed (shiftedGammaOne p M)) {b : tower}
    (nb : b ≠ 0) (fixedB : b ∈ slashFixed (Gamma1 M))
    (norm : cosetNorm (Fact.out : p.Prime).pos hm level (y.val^n) = b^n) :
    y.val ∈ slashFixed (shiftedGammaOne p M) := by
  let χ := radicalCharacter hn y fixed
  have tors (g : shiftedGammaOne p M) : χ g ^ n = 1 := Units.ext (ratio_power y fixed g)
  obtain ⟨t,per⟩ := exists_principal_fixed y.val
  have period (g : shiftedGammaOne p M) (hg : g.val ∈ Gamma t) : χ g = 1 := by
    apply Units.ext
    change modularSlash g.val y.val / y.val = 1
    rw [per g.val hg,div_self y.ne_zero]
  obtain ⟨ψ,ext,torsion⟩ := shifted_character_extends level cop pk χ tors t.property period
  have law (h : shiftedGammaOne p M) : modularSlash h.val y.val = (ψ h.val : tower)*y.val := by
    rw [ext h]
    exact (div_mul_cancel₀ _ y.ne_zero).symm
  obtain ⟨W,nW,pow,eigen⟩ := exists_character_norm (Fact.out : p.Prime).pos hm level hn y ψ torsion law
  have unity : (W/b)^n = 1 := by rw [div_pow,pow,norm,div_self (pow_ne_zero _ nb)]
  have invariant (g : Gamma1 M) : modularSlash g.val W = W := by
    have eqn := rootOfUnity_fixed hn unity g.val trivial
    rw [map_div₀,fixedB _ g.property] at eqn
    exact (div_left_inj' nb).mp eqn
  intro g hg
  let h : Gamma1 M := ⟨g,shifted_le (Fact.out : p.Prime).pos hg⟩
  have powOne : (ψ g : tower)^(p^2) = 1 := by
    apply mul_right_cancel₀ nW
    rw [one_mul,← eigen h,invariant]
  have unit : (ψ g : towerˣ) = 1 := (pow_eq_one_iff_of_coprime (cop.pow_left 2)).mp
    ⟨Units.ext powOne,torsion g⟩
  rw [law ⟨g,hg⟩,unit,Units.val_one,one_mul]

end OggCES.J1.Dilation

