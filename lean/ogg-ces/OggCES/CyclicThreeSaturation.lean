import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.Abel

/-! # Detecting three-saturation of a cyclic subgroup on a generator and the three-torsion -/

namespace OggCES
variable {G : Type*} [AddCommGroup G]

/-- A nonzero generator of a cyclic three-primary group has no third in that group. -/
private theorem eq_zero_of_generator_third {g : G} (torsion : ∃ k : ℕ, 3^k • g = 0)
    (a : ℤ) (eqn : g = (3 : ℕ) • (a • g)) : g = 0 := by
  obtain ⟨k, hk⟩ := torsion
  induction k with
  | zero => simpa only [pow_zero, one_smul] using hk
  | succ k ih =>
    apply ih
    calc
      3^k • g = 3^k • ((3 : ℕ) • (a • g)) := congrArg (fun z : G => 3^k • z) eqn
      _ = a • (3^(k+1) • g) := by rw [← mul_smul, ← pow_succ, smul_comm]
      _ = 0 := by rw [hk, smul_zero]

/-- Let H be a cyclic subgroup of a three-primary subgroup P. Then P = H
is tested on P[3] and on rational division of one generator of H. This does
not require a presentation or a cardinality for P. -/
theorem three_primary_cyclic_test (P H : AddSubgroup G) (inc : H ≤ P)
    (primary : ∀ x ∈ P, ∃ k : ℕ, 3^k • x = 0) (g : G) (hg : g ∈ H)
    (gen : ∀ x ∈ H, ∃ a : ℤ, a • g = x) :
    P ≤ H ↔ (∀ x ∈ P, (3 : ℕ) • x = 0 → x ∈ H) ∧
      (g ≠ 0 → ∀ x ∈ P, (3 : ℕ) • x ≠ g) := by
  constructor
  · intro full
    refine ⟨fun _ hx _ => full hx, fun nz x hx third => ?_⟩
    obtain ⟨a, rfl⟩ := gen x (full hx)
    exact nz (eq_zero_of_generator_third (primary g (inc hg)) a third.symm)
  rintro ⟨small, primitive⟩
  have divides (z : G) (hz : z ∈ P) (eqn : (3 : ℕ) • z = g) : z ∈ H := by
    by_cases zero : g = 0
    · exact small z hz (eqn.trans zero)
    · exact (primitive zero z hz eqn).elim
  have step (x : G) (hx : x ∈ P) (h3 : (3 : ℕ) • x ∈ H) : x ∈ H := by
    obtain ⟨a, rep⟩ := gen _ h3
    have subtract (q : ℤ) : (3 : ℤ) • (x - q • g) = (a-3*q) • g := by
      rw [smul_sub, ← mul_smul, sub_smul]
      exact congrArg (· - (3*q) • g) ((Nat.cast_smul_eq_nsmul ℤ 3 x).trans rep.symm)
    have subNat (q : ℤ) : (3 : ℕ) • (x - q • g) = (a-3*q) • g :=
      (Nat.cast_smul_eq_nsmul ℤ 3 _).symm.trans (subtract q)
    have inp (q : ℤ) : x - q • g ∈ P := P.sub_mem hx (P.zsmul_mem (inc hg) q)
    have recover (q : ℤ) (hz : x - q • g ∈ H) : x ∈ H := by
      simpa only [sub_add_cancel] using H.add_mem hz (H.zsmul_mem hg q)
    have cases : a-3*(a/3) = 0 ∨ a-3*(a/3) = 1 ∨ a-3*(a/3+1) = -1 := by omega
    rcases cases with h | h | h
    · apply recover (a/3) (small _ (inp _) ?_)
      rw [subNat, h, zero_smul]
    · apply recover (a/3) (divides _ (inp _) ?_)
      rw [subNat, h, one_smul]
    · apply recover (a/3+1)
      apply H.neg_mem_iff.mp
      apply divides _ (P.neg_mem (inp _))
      rw [show (3 : ℕ) • (-(x-(a/3+1) • g)) = -((3 : ℕ) • (x-(a/3+1) • g)) by abel,
        subNat, h, neg_one_smul, neg_neg]
  intro x hx
  obtain ⟨k, kill⟩ := primary x hx
  induction k generalizing x with
  | zero =>
    have z : x = 0 := by simpa only [pow_zero, one_smul] using kill
    simpa only [z] using H.zero_mem
  | succ k ih =>
    apply step x hx
    apply ih <;> first | exact P.nsmul_mem hx 3 | rwa [← mul_smul, ← pow_succ]

end OggCES

