import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

/-! # Two-subgroups under reduction at an odd prime

An involution in determinant one over ℤ/rᵉ is scalar. Reduction modulo
r therefore embeds every two-subgroup, including a Sylow two-subgroup. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix
open scoped MatrixGroups

variable {p e : ℕ} [Fact p.Prime]

def residueHom (he : 0<e) : ZMod (p^e) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p he.ne') _

theorem residue_ne_zero_iff_unit (he : 0<e) (x : ZMod (p^e)) :
    residueHom he x ≠ 0 ↔ IsUnit x := by
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out he,
    ne_eq,ZMod.natCast_eq_zero_iff]

private theorem scalar_square (he : 0<e) (odd : Odd p) (x : ZMod (p^e)) (hx : x*x=1) :
    x=1 ∨ x= -1 := by
  have prod : (x-1)*(x+1)=0 := by linear_combination hx
  let π := residueHom (p:=p) he
  have split : π x=1 ∨ π x= -1 := by
    simpa [π,map_mul,sub_eq_zero,add_eq_zero_iff_eq_neg] using congrArg π prod
  have n : (1:ZMod p) ≠ -1 := ZMod.ne_neg_self odd one_ne_zero
  rcases split with eqn | eqn
  · left
    have u : IsUnit (x+1) := (residue_ne_zero_iff_unit he _).mp (by
      change π (x+1)≠0
      rw [map_add,map_one,eqn,ne_eq,add_eq_zero_iff_eq_neg]
      exact n)
    exact sub_eq_zero.mp (u.mul_left_eq_zero.mp prod)
  · right
    have u : IsUnit (x-1) := (residue_ne_zero_iff_unit he _).mp (by
      change π (x-1)≠0
      rw [map_sub,map_one,eqn,ne_eq,sub_eq_zero]
      exact Ne.symm n)
    exact add_eq_zero_iff_eq_neg.mp (u.mul_right_eq_zero.mp prod)

/-- The only possible elements of order at most two at an odd prime power. -/
theorem sl_square_eq_one_iff (he : 0<e) (odd : Odd p) (g : SL(2,ZMod (p^e))) :
    g^2=1 ↔ g=1 ∨ g= -1 := by
  constructor
  · intro h
    have inv : g⁻¹=g := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using h)
    rw [SpecialLinearGroup.SL2_inv_expl] at inv
    have diag : g 1 1=g 0 0 := congrArg (fun z : SL(2,ZMod (p^e)) ↦ z 0 0) inv
    have hi : -g 0 1=g 0 1 := congrArg (fun z : SL(2,ZMod (p^e)) ↦ z 0 1) inv
    have lo : -g 1 0=g 1 0 := congrArg (fun z : SL(2,ZMod (p^e)) ↦ z 1 0) inv
    have h0 := (ZMod.add_self_eq_zero_iff_eq_zero (odd.pow) (a:=g 0 1)).mp (eq_neg_iff_add_eq_zero.mp hi.symm)
    have l0 := (ZMod.add_self_eq_zero_iff_eq_zero (odd.pow) (a:=g 1 0)).mp (eq_neg_iff_add_eq_zero.mp lo.symm)
    have det := (det_fin_two g.val).symm.trans g.property
    rw [diag,h0,zero_mul,sub_zero] at det
    rcases scalar_square he odd _ det with u | u
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.coe_one,diag,h0,l0,u]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.coe_neg,SpecialLinearGroup.coe_one,
        diag,h0,l0,u]
  · rintro (rfl|rfl) <;> simp

def slResidue (he : 0<e) : SL(2,ZMod (p^e)) →* SL(2,ZMod p) :=
  SpecialLinearGroup.map (residueHom he)

theorem slResidue_neg_one (he : 0<e) (odd : Odd p) : slResidue (p:=p) he (-1) ≠ 1 := by
  intro h
  have ev := congrArg (fun g : SL(2,ZMod p) ↦ g 0 0) h
  change residueHom (p:=p) he (-1) = 1 at ev
  rw [map_neg,map_one] at ev
  exact ZMod.ne_neg_self odd one_ne_zero ev.symm

/-- The reduction map is faithful on every two-subgroup, without requiring
a count of matrices in the congruence kernel. -/
theorem slResidue_injective_on_two_subgroup (he : 0<e) (odd : Odd p)
    (S : Subgroup SL(2,ZMod (p^e))) (two : IsPGroup 2 S) :
    Function.Injective ((slResidue he).comp S.subtype) := by
  let f := (slResidue (p:=p) he).comp S.subtype
  suffices kill : ∀ (k : ℕ) (x : S), f x=1 → x^(2^k)=1 → x=1 by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    obtain ⟨k,hk⟩ := two x
    exact kill k x hx hk
  intro k
  induction k with
  | zero => intro x _ hx; simpa using hx
  | succ k ih =>
    intro x hx hpow
    have xp : (x^2)^(2^k)=1 := by simpa only [← pow_mul,Nat.pow_succ'] using hpow
    have sq := ih (x^2) (by rw [map_pow,hx,one_pow]) xp
    have sq' : (x.val)^2=1 := congrArg Subtype.val sq
    rcases (sl_square_eq_one_iff he odd x.val).mp sq' with good | bad
    · exact Subtype.ext good
    · change slResidue he x.val=1 at hx
      exact (slResidue_neg_one he odd (bad ▸ hx)).elim

end OggCES.J0.DyadicCohomology

