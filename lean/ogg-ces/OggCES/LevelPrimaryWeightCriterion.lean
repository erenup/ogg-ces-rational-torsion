import OggCES.DiamondResidualWeights
import Mathlib.Algebra.Module.Torsion.Basic

/-! # Detecting nonzero p-primary quotients by mod-p diamond eigenspaces -/

noncomputable section
namespace OggCES.J1.Diamond

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]

private abbrev killed (p : ℕ) (G : Type*) [AddCommGroup G] := AddSubgroup.torsionBy G (p : ℤ)
local instance : Module (ZMod p) ↥(killed p G) := AddSubgroup.torsionBy.zmodModule

private def onKilled (T : AddMonoid.End G) : killed p G →+ killed p G where
  toFun x := ⟨T x.val, AddSubgroup.torsionBy.nsmul_iff.mpr
    ((T.map_nsmul p x.val).symm.trans ((congrArg T (AddSubgroup.torsionBy.nsmul_iff.mp x.property)).trans T.map_zero))⟩
  map_zero' := Subtype.ext T.map_zero
  map_add' x y := Subtype.ext (T.map_add x.val y.val)

private def residualAction (ρ : (ZMod p)ˣ →* AddMonoid.End G) :
    (ZMod p)ˣ →* Module.End (ZMod p) ↥(killed p G) where
  toFun a := (onKilled (p:=p) (ρ a)).toZModLinearMap p
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (congrArg (fun T : AddMonoid.End G ↦ T x.val) ρ.map_one)
  map_mul' a b := LinearMap.ext fun x ↦ Subtype.ext (congrArg (fun T : AddMonoid.End G ↦ T x.val) (ρ.map_mul a b))

omit [Fact p.Prime] in
private theorem has_order_prime {k : ℕ} {x : G} (non : x ≠ 0) (kill : p^k • x=0) :
    ∃ y : G, y≠0 ∧ p • y=0 := by
  induction k generalizing x with
  | zero => exact (non (by simpa only [pow_zero,one_smul] using kill)).elim
  | succ k ih =>
    by_cases h : p • x=0
    · exact ⟨x,non,h⟩
    · exact ih h (by rw [← mul_smul,← pow_succ]; exact kill)

private theorem val_smul (c : ZMod p) (y : killed p G) : (c • y).val = c.val • y.val := by
  have h := Nat.cast_smul_eq_nsmul (ZMod p) c.val y
  rw [ZMod.natCast_zmod_val] at h
  exact (congrArg Subtype.val h).trans ((killed p G).subtype.map_nsmul c.val y)

/-- Detect a nonzero p-primary group through the even power characters in its
p-torsion. This applies to groups of arbitrarily large p-power exponent. -/
theorem nonzero_primary_iff_even_weight (large : 5 ≤ p) (ρ : (ZMod p)ˣ →* AddMonoid.End G)
    (primary : ∀ x : G, ∃ k : ℕ, p^k • x = 0) (sign : ρ (-1) = 1)
    (trace : ∀ x : G, ∑ a : (ZMod p)ˣ, ρ a x = 0) :
    (∃ x : G, x ≠ 0) ↔ ∃ i : ℕ, 0 < i ∧ i < p-1 ∧ Even i ∧
      ∃ y : G, y ≠ 0 ∧ addOrderOf y = p ∧ ∀ d : (ZMod p)ˣ, ρ d y = ((d : ZMod p)^i).val • y := by
  classical
  constructor
  · rintro ⟨x,nx⟩
    obtain ⟨k,hk⟩ := primary x
    obtain ⟨z,nz,hz⟩ := has_order_prime nx hk
    let w : killed p G := ⟨z,AddSubgroup.torsionBy.nsmul_iff.mpr hz⟩
    have nw : w≠0 := fun h ↦ nz (congrArg Subtype.val h)
    have s : residualAction ρ (-1)=1 := LinearMap.ext fun v ↦
      Subtype.ext (congrArg (fun T : AddMonoid.End G ↦ T v.val) sign)
    have t (v : killed p G) : ∑ d : (ZMod p)ˣ, residualAction ρ d v = 0 := by
      apply (killed p G).subtype_injective
      rw [map_sum,map_zero]
      exact trace v.val
    obtain ⟨i,lo,hi,ev,y,ny,weights⟩ := exists_even_weight (residualAction ρ) large s t nw
    have ny' : y.val ≠ 0 := fun h ↦ ny (Subtype.ext h)
    exact ⟨i,lo,hi,ev,y.val,ny',addOrderOf_eq_prime (AddSubgroup.torsionBy.nsmul_iff.mp y.property) ny',
      fun d ↦ (congrArg Subtype.val (weights d)).trans (val_smul _ y)⟩
  · rintro ⟨_,_,_,_,y,hy,_,_⟩
    exact ⟨y,hy⟩

end OggCES.J1.Diamond
