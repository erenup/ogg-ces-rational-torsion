import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Representations on a primary subgroup modulo an invariant subgroup -/

noncomputable section
namespace OggCES.PrimaryQuotient

variable {G : Type*} [AddCommGroup G] {U : Type*} [Monoid U]
variable (p : ℕ) (C : AddSubgroup G)

private abbrev P (p : ℕ) (G : Type*) [AddCommGroup G] := AddCommGroup.primaryComponent G p
private abbrev H := C.comap (P p G).subtype

/-- The image of the p-primary subgroup in the quotient by C. -/
abbrev PrimaryMod := P p G ⧸ H p C

/-- Send a primary element to its class modulo the subgroup. -/
def projection : P p G →+ PrimaryMod p C := QuotientAddGroup.mk' (H p C)

theorem projection_surjective : Function.Surjective (projection p C) := QuotientAddGroup.mk'_surjective _

private def liftPrimary (T : AddMonoid.End G) : P p G →+ P p G :=
  (T.comp (P p G).subtype).codRestrict (P p G) fun x ↦ by
    obtain ⟨k,hk⟩ := x.property
    exact ⟨k,(T.map_nsmul (p^k) x.val).symm.trans ((congrArg T hk).trans T.map_zero)⟩

variable (ρ : U →* AddMonoid.End G) (stable : ∀ d, C ≤ C.comap (ρ d))

/-- The induced action on the quotient of the primary subgroup. -/
def action : U →* AddMonoid.End (PrimaryMod p C) where
  toFun a := QuotientAddGroup.map (H p C) (H p C) (liftPrimary p (ρ a)) (fun _ hz ↦ stable a hz)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (H p C) x
    exact congrArg (QuotientAddGroup.mk' (H p C)) (Subtype.ext (congrArg (fun T : AddMonoid.End G ↦ T z.val) ρ.map_one))
  map_mul' a b := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (H p C) x
    exact congrArg (QuotientAddGroup.mk' (H p C)) (Subtype.ext (congrArg (fun T : AddMonoid.End G ↦ T z.val) (ρ.map_mul a b)))

theorem action_projection (a : U) (z y : P p G) (eqn : ρ a z.val = y.val) :
    action p C ρ stable a (projection p C z) = projection p C y :=
  congrArg (projection p C) (show liftPrimary p (ρ a) z = y from Subtype.ext eqn)

theorem action_eq_one {a : U} (h : ρ a=1) : action p C ρ stable a=1 := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (H p C) x
  exact congrArg (QuotientAddGroup.mk' (H p C)) (Subtype.ext (congrArg (fun T : AddMonoid.End G ↦ T z.val) h))

theorem action_trace [Fintype U] (trace : ∀ z : P p G, ∑ d : U, ρ d z.val=0) (x : PrimaryMod p C) :
    ∑ d : U, action p C ρ stable d x = 0 := by
  classical
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (H p C) x
  have hz : ∑ d : U, liftPrimary p (ρ d) z=0 := by
    apply (P p G).subtype_injective
    rw [map_sum,map_zero]
    exact trace z
  let q := QuotientAddGroup.mk' (H p C)
  change ∑ d : U, q (liftPrimary p (ρ d) z) = 0
  rw [← map_sum,hz,map_zero]

theorem killed_by_power (x : PrimaryMod p C) : ∃ k : ℕ, p^k • x=0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (H p C) x
  obtain ⟨k,hk⟩ := z.property
  let q := QuotientAddGroup.mk' (H p C)
  have h : p^k • z=0 := Subtype.ext hk
  exact ⟨k,(q.map_nsmul (p^k) z).symm.trans ((congrArg q h).trans q.map_zero)⟩

theorem containment_iff : P p G ≤ C ↔ ∀ x : PrimaryMod p C, x=0 := by
  constructor
  · intro h x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (H p C) x
    exact (QuotientAddGroup.eq_zero_iff (N:=H p C) z).mpr (h z.property)
  · intro h z hz
    let a : P p G := ⟨z,hz⟩
    exact (QuotientAddGroup.eq_zero_iff (N:=H p C) a).mp (h _)

end OggCES.PrimaryQuotient
