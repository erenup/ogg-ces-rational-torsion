import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-! # Testing an odd-order torsion subgroup on simultaneous signs of commuting involutions -/

namespace OggCES

/-- For a finite family of commuting involutions, containment of points killed
by an odd integer can be checked on the simultaneous sign eigenspaces. -/
theorem mem_of_joint_involution_signs {G I : Type*} [AddCommGroup G]
    (w : I → G →+ G) (square : ∀ i x, w i (w i x) = x)
    (comm : ∀ i j x, w i (w j x) = w j (w i x))
    (H : AddSubgroup G) {m : ℕ} (odd : m.Coprime 2) (S : Finset I)
    (test : ∀ x : G, m • x = 0 → (∀ i ∈ S, w i x = x ∨ w i x = -x) → x ∈ H)
    (x : G) (kill : m • x = 0) : x ∈ H := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => exact test x kill (by simp)
  | @insert i s _ ih =>
    apply ih _ x kill
    intro y hy signs
    have projected (j : I) (hj : j ∈ insert i s) :
        (w j (y + w i y) = y + w i y ∨ w j (y + w i y) = -(y + w i y)) ∧
        (w j (y - w i y) = y - w i y ∨ w j (y - w i y) = -(y - w i y)) := by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · refine ⟨Or.inl ?_, Or.inr ?_⟩
        · rw [map_add, square, add_comm]
        · rw [map_sub, square, neg_sub]
      · rcases signs j hj with eqn | eqn
        · exact ⟨Or.inl (by rw [map_add, comm j i, eqn]), Or.inl (by rw [map_sub, comm j i, eqn])⟩
        · constructor <;> right
          · rw [map_add, comm j i, eqn, map_neg, neg_add]
          · rw [map_sub, comm j i, eqn, map_neg]; abel
    have im : m • w i y = 0 := by rw [← map_nsmul, hy, map_zero]
    have plus := test (y + w i y) (by rw [nsmul_add, hy, im, add_zero]) (fun j hj => (projected j hj).1)
    have minus := test (y - w i y) (by rw [nsmul_sub, hy, im, sub_self]) (fun j hj => (projected j hj).2)
    have two : (2 : ℕ) • y ∈ H := by
      rw [two_nsmul, show y + y = (y + w i y) + (y - w i y) by abel]
      exact H.add_mem plus minus
    let q := QuotientAddGroup.mk' H
    apply (QuotientAddGroup.eq_zero_iff (N := H) y).mp
    apply (nsmul_eq_zero_iff_of_coprime odd).mp
    change m • q y = 0 ∧ (2 : ℕ) • q y = 0
    rw [← map_nsmul, ← map_nsmul, hy, map_zero]
    exact ⟨rfl, (QuotientAddGroup.eq_zero_iff (N := H) _).mpr two⟩

end OggCES

