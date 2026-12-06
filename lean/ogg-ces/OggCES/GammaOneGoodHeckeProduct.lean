import OggCES.GammaOneGoodHeckeCosets
import OggCES.GammaOneDiamondPullback
import OggCES.GammaOneNormReciprocity

/-! # The good Hecke product in the rational function field of X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodHecke

open CongruenceSubgroup ModularCurve OggCES.J0 CongruenceFourier
open OggCES.J1.Fourier OggCES.J1.Dilation
open scoped MatrixGroups

variable {r N : ℕ} [Fact r.Prime] (cop : r.Coprime N)

private def branch (q : Cosets N r) : tower ≃+* tower := modularSlash q.out.val⁻¹

omit [Fact r.Prime] in
private theorem branch_mk {x : tower} (hx : x ∈ slashFixed (subgroup N r)) (g : Gamma1 N) :
    branch (g : Cosets N r) x = modularSlash g.val⁻¹ x := by
  let a := (g : Cosets N r).out
  have h : (a : Cosets N r) = g := Quotient.out_eq _
  have lower : a⁻¹*g ∈ (Gamma0 r).subgroupOf (Gamma1 N) := QuotientGroup.eq.mp h
  have mem : a.val⁻¹ * g.val ∈ subgroup N r :=
    ⟨(Gamma1 N).mul_mem ((Gamma1 N).inv_mem a.property) g.property,lower⟩
  have eqn : g.val⁻¹ = (a.val⁻¹*g.val)⁻¹*a.val⁻¹ := by group
  change modularSlash a.val⁻¹ x = modularSlash g.val⁻¹ x
  rw [eqn,modularSlash_mul,hx _ ((subgroup N r).inv_mem mem)]

private def normProduct : tower →* tower := by
  let _ := Fintype.ofEquiv (Option (ZMod r)) (representatives cop)
  exact ∏ q : Cosets N r, (branch q).toMonoidHom

private theorem normProduct_apply (x : tower) :
    let _ := Fintype.ofEquiv (Option (ZMod r)) (representatives cop)
    normProduct cop x = ∏ q : Cosets N r, branch q x := by
  let _ := Fintype.ofEquiv (Option (ZMod r)) (representatives cop)
  exact MonoidHom.finsetProd_apply _ _ _

private theorem normProduct_fixed {x : tower} (hx : x ∈ slashFixed (subgroup N r)) :
    normProduct cop x ∈ slashFixed (Gamma1 N) := by
  classical
  let _ := Fintype.ofEquiv (Option (ZMod r)) (representatives cop)
  intro g hg
  let a : Gamma1 N := ⟨g⁻¹,inv_mem hg⟩
  have act (q : Cosets N r) : modularSlash g (branch q x) = branch (a • q) x := by
    obtain ⟨b,rfl⟩ := Quotient.exists_rep q
    rw [MulAction.Quotient.smul_mk,branch_mk hx,branch_mk hx]
    change modularSlash g (modularSlash b.val⁻¹ x) = modularSlash (g⁻¹*b.val)⁻¹ x
    rw [mul_inv_rev,inv_inv,modularSlash_mul]
  rw [normProduct_apply,map_prod]
  simp only [act]
  exact Equiv.prod_comp (MulAction.toPerm a) (fun q : Cosets N r ↦ branch q x)

private theorem normProduct_representatives {x : tower} (hx : x ∈ slashFixed (subgroup N r)) :
    normProduct cop x = ∏ i : Option (ZMod r), modularSlash (representative cop i).val x := by
  let _ := Fintype.ofEquiv (Option (ZMod r)) (representatives cop)
  rw [normProduct_apply,← (representatives cop).prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  change branch (((representative cop i)⁻¹ : Gamma1 N) : Cosets N r) x = _
  rw [branch_mk hx,Subgroup.coe_inv,inv_inv]

omit [Fact r.Prime] in
private theorem determinant_subgroup {d : (ZMod (r*N))ˣ} {g h : SL(2,ℤ)}
    (rel : determinantConjugate d g h) : g ∈ subgroup N r ↔ h ∈ subgroup N r := by
  obtain ⟨_,_,c,_⟩ := DyadicCohomology.det_relation_map (dvd_mul_right r N) rel
  change (g ∈ Gamma1 N ∧ g ∈ Gamma0 r) ↔ (h ∈ Gamma1 N ∧ h ∈ Gamma0 r)
  rw [determinant_gammaOne (dvd_mul_left N r) rel,Gamma0_mem,Gamma0_mem,c,Units.mul_right_eq_zero]

private theorem normProduct_galois [NeZero N] {x : tower} (hx : x ∈ slashFixed (subgroup N r))
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (fixed : towerGalois σ x = x) :
    towerGalois σ (normProduct cop x) = normProduct cop x := by
  classical
  let _ := Fintype.ofEquiv (Option (ZMod r)) (representatives cop)
  let n : ℕ+ := ⟨r*N,Nat.mul_pos (Fact.out : r.Prime).pos (NeZero.pos N)⟩
  let d := levelDeterminant n σ
  let lift (g : Gamma1 N) : Gamma1 N :=
    ⟨(exists_determinant_lift n.property.ne' d g.val).choose,
      (determinant_gammaOne (dvd_mul_left N r)
        (exists_determinant_lift n.property.ne' d g.val).choose_spec).mp g.property⟩
  have rel (g : Gamma1 N) : determinantConjugate d g.val (lift g).val :=
    (exists_determinant_lift n.property.ne' d g.val).choose_spec
  let perm : Equiv.Perm (Cosets N r) := Equiv.ofBijective (fun q ↦ (lift q.out : Cosets N r))
    (Function.Injective.bijective_of_finite (by
      intro a b eqn
      have post : (lift a.out)⁻¹ * lift b.out ∈ (Gamma0 r).subgroupOf (Gamma1 N) :=
        QuotientGroup.eq.mp eqn
      have both : (lift a.out).val⁻¹*(lift b.out).val ∈ subgroup N r :=
        ⟨(Gamma1 N).mul_mem ((Gamma1 N).inv_mem (lift a.out).property) (lift b.out).property,post⟩
      have pre := (determinant_subgroup ((rel a.out).inv.mul (rel b.out))).mpr both
      have mem : a.out⁻¹ * b.out ∈ (Gamma0 r).subgroupOf (Gamma1 N) := pre.2
      exact (Quotient.out_eq a).symm.trans ((QuotientGroup.eq.mpr mem).trans (Quotient.out_eq b))))
  have principal : x ∈ principalFixed n := by
    intro g hg
    have m := Gamma_mem.mp (TraceCongruence.gamma_anti (dvd_mul_left N r) hg)
    have k := Gamma_mem.mp (TraceCongruence.gamma_anti (dvd_mul_right r N) hg)
    exact hx g ⟨(Gamma1_mem N g).mpr ⟨m.1,m.2.2.2,m.2.2.1⟩,Gamma0_mem.mpr k.2.2.1⟩
  have transport (q : Cosets N r) : towerGalois σ (branch q x) = branch (perm q) x := by
    change towerGalois σ (modularSlash q.out.val⁻¹ x) = branch (lift q.out : Cosets N r) x
    rw [branch_mk hx,full_reciprocity_at_level σ (rel q.out).inv principal,fixed]
  rw [normProduct_apply,map_prod]
  simp only [transport]
  exact Equiv.prod_comp perm (fun q : Cosets N r ↦ branch q x)

include cop in
private theorem dilated_fixed {x : tower} (hx : x ∈ slashFixed (Gamma1 N)) :
    towerMultiply (Fact.out : r.Prime).pos x ∈ slashFixed (subgroup N r) := by
  let hr := (Fact.out : r.Prime).pos
  intro g hg
  have gN := J0.GoodHecke.lower_iff.mp (Gamma1_in_Gamma0 N hg.1)
  have gr := J0.GoodHecke.lower_iff.mp hg.2
  have upper : g ∈ Gamma0 (r*N) := J0.GoodHecke.lower_iff.mpr (by
    rw [Nat.cast_mul]
    exact cop.isCoprime.mul_dvd gr gN)
  obtain ⟨h,⟨hg0,rel⟩,_⟩ := dilation_existsUnique hr g upper
  obtain ⟨a,b,_⟩ := gammaOne_entries.mp hg.1
  have hh : h ∈ Gamma1 N := gammaOne_entries.mpr
    ⟨rel.1.symm ▸ a,rel.2.2.2.symm ▸ b,J0.GoodHecke.lower_iff.mp hg0.1⟩
  apply (towerDivide hr).injective
  rw [divide_slash hr rel,towerDivide_multiply,hx h hh]

/-- Product over the actual good-prime cosets, descended to the original arithmetic field. -/
def onFunctions [NeZero N] : x1FunctionField N →* x1FunctionField N := by
  let a := (slashFixed (Gamma1 N)).subtype.comp (towerEmbedding N)
  let b := (a.comp (Diamond.pullback N (ZMod.unitOfCoprime r cop)).toRingHom)
  let m := (towerMultiply (Fact.out : r.Prime).pos).comp b
  let t := (normProduct cop).comp m.toMonoidHom
  let result : x1FunctionField N →* rationalFixedField N := {
    toFun := fun f ↦ ⟨t f,by
      have hx := dilated_fixed cop (towerEmbedding N (Diamond.pullback N (ZMod.unitOfCoprime r cop) f)).property
      apply (mem_rationalFixedField N _).mpr
      refine ⟨normProduct_fixed cop hx,fun σ ↦ normProduct_galois cop hx σ ?_⟩
      apply Subtype.ext
      rw [towerGalois_val]
      exact (DyadicCharacter.RationalTower.multiply (Fact.out : r.Prime).pos
        (towerEmbedding_galois N (Diamond.pullback N (ZMod.unitOfCoprime r cop) f))) _⟩
    map_one' := Subtype.ext (map_one t)
    map_mul' f g := Subtype.ext (map_mul t f g) }
  exact (arithmeticTowerEquiv N).symm.toMonoidHom.comp result

theorem tower_onFunctions_cosets [NeZero N] (f : x1FunctionField N) :
    (towerEmbedding N (onFunctions cop f)).val = ∏ i : Option (ZMod r),
      modularSlash (representative cop i).val (towerMultiply (Fact.out : r.Prime).pos
        (towerEmbedding N (Diamond.pullback N (ZMod.unitOfCoprime r cop) f)).val) := by
  change ((arithmeticTowerEquiv N) ((arithmeticTowerEquiv N).symm _)).val = _
  rw [RingEquiv.apply_symm_apply]
  exact normProduct_representatives cop
    (dilated_fixed cop (towerEmbedding N (Diamond.pullback N (ZMod.unitOfCoprime r cop) f)).property)

end OggCES.J1.GoodHecke

