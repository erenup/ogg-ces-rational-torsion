import OggCES.GoodHeckeCosets

/-! # Pairing the nonzero branches at an order-two elliptic point -/

namespace OggCES.J0.DyadicCharacter

/-- For an odd twist prime, the branches j and −j form two-element orbits away
from zero. An even order constant on these orbits has total divisible by four. -/
theorem four_dvd_branch_sum {r : ℕ} [Fact r.Prime] (odd : r ≠ 2)
    (e : ZMod r → ℤ) (inside : ∀ j, (2:ℤ) ∣ e j) (orbit : ∀ j, e j = e (-j)) :
    (4:ℤ) ∣ (∑ j, e j) - e 0 := by
  classical
  have two : (2:ZMod r) ≠ 0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    exact odd ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide : Nat.Prime 2)).mp dv)
  have calcSum (s : Finset (ZMod r)) : 0 ∉ s → (∀ i ∈ s, -i ∈ s) → (4:ℤ) ∣ ∑ i ∈ s, e i := by
    induction s using Finset.strongInductionOn
    case _ s ih =>
      intro zero closed
      by_cases has : s.Nonempty
      · obtain ⟨i,hi⟩ := has
        have ni : i ≠ 0 := fun eqn ↦ zero (eqn ▸ hi)
        have diff : i ≠ -i := by
          intro eqn
          exact (mul_ne_zero two ni) (by linear_combination eqn : 2*i=0)
        let pair : Finset (ZMod r) := {i,-i}
        have sub : pair ⊆ s := by
          intro j hj
          rcases (show j = i ∨ j = -i by simpa [pair] using hj) with rfl | rfl
          · exact hi
          · exact closed _ hi
        have perm (j : ZMod r) : -j ∈ pair → j ∈ pair := by
          intro hj
          rcases (show -j = i ∨ -j = -i by simpa [pair] using hj) with e₁ | e₂
          · have h : j = -i := by simpa using congrArg Neg.neg e₁
            simp [pair,h]
          · simp [pair,neg_inj.mp e₂]
        have smaller := ih (s \ pair) (Finset.sdiff_ssubset sub ⟨i,by simp [pair]⟩)
          (fun h ↦ zero (Finset.mem_sdiff.mp h).1) (fun j hj ↦ Finset.mem_sdiff.mpr
            ⟨closed _ (Finset.mem_sdiff.mp hj).1,fun h ↦ (Finset.mem_sdiff.mp hj).2 (perm j h)⟩)
        obtain ⟨q,hq⟩ := inside i
        have four : (4:ℤ) ∣ ∑ j ∈ pair, e j := by
          refine ⟨q,?_⟩
          simp [pair,diff,← orbit i,hq]
          ring
        rw [← Finset.sum_sdiff sub]
        exact dvd_add smaller four
      · simp [Finset.not_nonempty_iff_eq_empty.mp has]
  have all := calcSum (Finset.univ.erase 0) (by simp) (fun j hj ↦ by
    simpa only [Finset.mem_erase,Finset.mem_univ,and_true,neg_ne_zero] using Finset.ne_of_mem_erase hj)
  rw [← Finset.sum_erase_add Finset.univ e (Finset.mem_univ (0:ZMod r)),add_sub_cancel_right]
  exact all

end OggCES.J0.DyadicCharacter
