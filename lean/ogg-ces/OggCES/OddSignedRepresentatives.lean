import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel

/-! # Odd-order simultaneous eigenclasses have integral signed representatives -/

namespace OggCES

variable {A B I : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The additive endomorphism with the chosen sign. -/
def signHom (A : Type*) [AddCommGroup A] (positive : Bool) : A →+ A :=
  if positive then AddMonoidHom.id A else -(AddMonoidHom.id A)

theorem sign_commutes (f : A →+ B) (e : Bool) (a : A) :
    f (signHom A e a) = signHom B e (f a) := by cases e <;> simp [signHom]

theorem sign_twice (e : Bool) (a : A) : signHom A e (signHom A e a) = a := by
  cases e <;> simp [signHom]

/-- Simultaneous integral sign eigensubgroup, before any scalar extension. -/
def jointSignSubgroup (w : I → A →+ A) (e : I → Bool) : AddSubgroup A where
  carrier := {x | ∀ i, w i x = signHom A (e i) x}
  zero_mem' i := by rw [map_zero, map_zero]
  add_mem' hx hy i := by rw [map_add, hx i, hy i, map_add]
  neg_mem' hx i := by rw [map_neg, hx i, map_neg]

/-- If f is equivariant and x in its image has odd order, the signs of x
can all be imposed on a single representative over the integers. -/
theorem exists_signed_preimage_of_odd {w : I → A →+ A} {v : I → B →+ B}
    (square : ∀ i a, w i (w i a) = a) (comm : ∀ i j a, w i (w j a) = w j (w i a))
    (f : A →+ B) (inter : ∀ i a, f (w i a) = v i (f a)) (e : I → Bool)
    (S : Finset I) (x : B) (image : x ∈ f.range) {m : ℕ} (odd : Odd m) (kill : m • x = 0)
    (signs : ∀ i, v i x = signHom B (e i) x) :
    ∃ a : A, f a = x ∧ ∀ i ∈ S, w i a = signHom A (e i) a := by
  classical
  obtain ⟨k, mk⟩ := odd
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := image
    exact ⟨a, ha, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a, rep, old⟩ := ih
    let b := a + signHom A (e i) (w i a)
    have fb : f b = (2 : ℕ) • x := by
      dsimp only [b]
      rw [map_add, sign_commutes, inter, rep, signs, sign_twice, two_nsmul]
    have eig (j : I) (hj : j ∈ insert i s) : w j b = signHom A (e j) b := by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · dsimp only [b]
        rw [map_add, sign_commutes, square, map_add, sign_twice, add_comm]
      · dsimp only [b]
        rw [map_add, sign_commutes, comm j i, old j hj, sign_commutes (w i), map_add]
        exact congrArg (_ + ·) (sign_commutes (signHom A (e i)) (e j) _)
    refine ⟨(k+1) • b, ?_, fun j hj => ?_⟩
    · rw [map_nsmul, fb, ← mul_smul, show (k+1)*2 = m+1 by omega, add_smul, kill, one_smul, zero_add]
    · rw [map_nsmul, eig j hj, map_nsmul]

end OggCES

