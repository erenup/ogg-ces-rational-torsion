import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Subgroups with a quotient of order coprime to a direct factor -/

namespace OggCES

/-- If the quotient has order coprime to the first factor, that factor lies in
the subgroup. The residual subgroup of the second factor has the stated index. -/
theorem subgroup_of_coprime_factor {G A P Q : Type*}
    [AddCommGroup G] [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]
    (H : AddSubgroup G) (e : G ≃+ A × P) (q : (G ⧸ H) ≃+ Q)
    (cop : (Nat.card A).Coprime (Nat.card Q)) :
    ∃ K : AddSubgroup P, Nat.card P = Nat.card Q * Nat.card K ∧ Nonempty (H ≃+ A × K) := by
  let F := q.toAddMonoidHom.comp (QuotientAddGroup.mk' H)
  let f := F.comp e.symm.toAddMonoidHom
  let g := f.comp (AddMonoidHom.inr A P)
  have left (a : A) : f (a,0) = 0 := by
    let t := f.comp (AddMonoidHom.inl A P)
    exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
      ((addOrderOf_map_dvd t a).trans (addOrderOf_dvd_natCard a)) (addOrderOf_dvd_natCard (t a)))
  have right (a : A) (p : P) : f (a,p) = g p := by
    calc f (a,p) = f ((a,0)+(0,p)) := by simp
         _ = f (0,p) := by rw [map_add,left,zero_add]
         _ = g p := rfl
  have onto : Function.Surjective f := (q.surjective.comp (QuotientAddGroup.mk'_surjective H)).comp e.symm.surjective
  have gonto : Function.Surjective g := by
    intro x
    obtain ⟨⟨a,p⟩,rfl⟩ := onto x
    exact ⟨p,(right a p).symm⟩
  have mem (x : G) : x ∈ H ↔ g (e x).2 = 0 := by
    have ev : f ((e x).1,(e x).2) = F x := congrArg F (e.symm_apply_apply x)
    rw [← right (e x).1 (e x).2,ev]
    change x ∈ H ↔ q ((QuotientAddGroup.mk' H) x) = 0
    constructor
    · exact fun hx ↦ (congrArg q ((QuotientAddGroup.eq_zero_iff x).mpr hx)).trans q.map_zero
    · exact fun hx ↦ (QuotientAddGroup.eq_zero_iff x).mp (q.injective (hx.trans q.map_zero.symm))
  refine ⟨g.ker,?_,?_⟩
  · rw [g.ker.card_eq_card_quotient_mul_card_addSubgroup,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g gonto).toEquiv]
  · refine ⟨{
      toFun := fun x ↦ ((e x.val).1,⟨(e x.val).2,(mem x.val).mp x.property⟩)
      invFun := fun z ↦ ⟨e.symm (z.1,z.2.val),(mem _).mpr (by rw [e.apply_symm_apply]; exact z.2.property)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun z ↦ Prod.ext (congrArg (fun w : A × P ↦ w.1) (e.apply_symm_apply (z.1,z.2.val)))
        (Subtype.ext (congrArg (fun w : A × P ↦ w.2) (e.apply_symm_apply (z.1,z.2.val))))
      map_add' := fun x y ↦ Prod.ext (congrArg (fun w : A × P ↦ w.1) (e.map_add x.val y.val))
        (Subtype.ext (congrArg (fun w : A × P ↦ w.2) (e.map_add x.val y.val)))
    }⟩

end OggCES

