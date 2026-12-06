import OggCES.GammaOneFourierCuspColumns
import OggCES.GammaOneFourierCuspCover
import OggCES.GammaOneGeometricCusps

/-! # The double-coset description of the actual geometric cusps of X₁(N) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup ModularGroup
open scoped MatrixGroups
variable (N : ℕ) [NeZero N]

private def preservesCusps : Subgroup SL(2,ℤ) where
  carrier := {b | ∀ g, fourierCuspPlace N (g*b) = fourierCuspPlace N g}
  one_mem' := fun g ↦ by rw [mul_one]
  mul_mem' := by
    intro a b ha hb g
    rw [← mul_assoc,hb,ha]
  inv_mem' := by
    intro a ha g
    exact (by simpa only [inv_mul_cancel_right] using (ha (g*a⁻¹)).symm)

abbrev infinityStabilizer : Subgroup SL(2,ℤ) := Subgroup.zpowers T ⊔ Subgroup.zpowers (-1)

private theorem fourierCuspPlace_right (g b : SL(2,ℤ)) (h : b ∈ infinityStabilizer) :
    fourierCuspPlace N (g*b) = fourierCuspPlace N g := by
  have le : infinityStabilizer ≤ preservesCusps N := by
    apply sup_le
    · apply Subgroup.zpowers_le.mpr
      intro g
      simpa only [zpow_one] using fourierCuspPlace_translation (N:=N) g 1
    · apply Subgroup.zpowers_le.mpr
      intro g
      simpa only [mul_neg,mul_one] using fourierCuspPlace_neg (N:=N) g
  exact le h g

abbrev CuspDoubleCosets (N : ℕ) := DoubleCoset.Quotient (Gamma1 N : Set SL(2,ℤ))
  (infinityStabilizer : Set SL(2,ℤ))

abbrev GeometricCusps (N : ℕ) := {v : GeometricPlace N // v.ord (geometricJ N) < 0}

/-- The geometric realization of a cusp double coset is the place obtained by slashing with its representative. -/
def geometricCuspOfCoset : CuspDoubleCosets N → GeometricCusps N :=
  Quotient.lift (fun g ↦ ⟨fourierCuspPlace N g,fourierCuspPlace_pole N g⟩) (by
    intro g h eqn
    obtain ⟨a,ha,b,hb,rfl⟩ := DoubleCoset.rel_iff.mp eqn
    apply Subtype.ext
    exact ((fourierCuspPlace_right N _ _ hb).trans (fourierCuspPlace_left g a ha)).symm)

@[simp] theorem geometricCuspOfCoset_mk (g : SL(2,ℤ)) :
    (geometricCuspOfCoset N (DoubleCoset.mk (Gamma1 N) infinityStabilizer g)).val = fourierCuspPlace N g := rfl

/-- The natural realization is bijective at every positive level. -/
theorem geometricCuspOfCoset_bijective : Function.Bijective (geometricCuspOfCoset N) := by
  have card : Nat.card (GeometricCusps N) = Nat.card (CuspDoubleCosets N) :=
    natCard_place_ord_neg_laurentBaseChange_gamma1_eq_natCard_doubleCoset
      (AlgebraicClosure ℚ) N (geometricJ N) rfl
  let P := GeometricCusps N
  have finiteP : Finite P := by
    obtain ⟨D,_,_,orders⟩ := exists_invariant_principal N (show rationalCoordinate N ≠ 0 from
      fun z ↦ (geometricJ_ne_zero N) (by rw [← rationalCoordinate_geometric,z,map_zero]))
    have incl : {v : GeometricPlace N | v.ord (geometricJ N) < 0} ⊆ D.val.support := by
      intro v hv
      rw [rationalCoordinate_geometric] at orders
      exact Finsupp.mem_support_iff.mpr ((orders v).trans_lt hv).ne
    exact (D.val.support.finite_toSet.subset incl).to_subtype
  have : Nonempty P := ⟨⟨infinityPlace N,infinity_pole N⟩⟩
  let : Finite (CuspDoubleCosets N) := (Nat.card_pos_iff.mp (card ▸ (Nat.card_pos (α:=P)))).2
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,card.symm⟩
  intro v
  obtain ⟨g,hg⟩ := exists_fourierCuspPlace N v.val v.property
  exact ⟨DoubleCoset.mk (Gamma1 N) infinityStabilizer g,Subtype.ext hg⟩

/-- Two integral matrices define the same actual place precisely when one is
obtained from the other by Γ₁(N) on the left and the infinity stabilizer on the right. -/
theorem fourierCuspPlace_eq_iff (g h : SL(2,ℤ)) :
    fourierCuspPlace N g = fourierCuspPlace N h ↔
      ∃ a ∈ Gamma1 N, ∃ b ∈ infinityStabilizer, h = a*g*b := by
  rw [← DoubleCoset.eq]
  exact ⟨fun H ↦ (geometricCuspOfCoset_bijective N).1 (Subtype.ext H),
    fun H ↦ congrArg (fun q ↦ (geometricCuspOfCoset N q).val) H⟩

end OggCES.J1.Cuspidal

