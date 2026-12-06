import OggCES.GoodHeckeCosets

/-! # Summation along the three-cycles of an elliptic stabilizer -/

namespace OggCES.J0.CubicDescent
open Matrix CongruenceSubgroup
open scoped MatrixGroups

/-- The diagonal ratio of a trace-one level matrix is a nontrivial cube root of
unity in the residue field away from three. -/
theorem elliptic_branch_ratio {N r : ℕ} [Fact r.Prime] (away : r ≠ 3) (lev : r ∣ N)
    (g : Gamma0 N) (trace_one : g.val 0 0 + g.val 1 1 = 1) :
    let u := (g.val 1 1 : ZMod r)^2
    u^3=1 ∧ u≠1 := by
  let a : ZMod r := g.val 0 0
  let d : ZMod r := g.val 1 1
  have c : (g.val 1 0 : ZMod r)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((show (r:ℤ) ∣ (N:ℤ) by exact_mod_cast lev).trans (GoodHecke.lower_iff.mp g.property))
  have determinant := congrArg (Int.cast (R:=ZMod r)) ((det_fin_two g.val.val).symm.trans g.val.property)
  have ad : a*d=1 := by simpa [a,d,c] using determinant
  have tr : a+d=1 := by simpa [a,d] using congrArg (Int.cast (R:=ZMod r)) trace_one
  have quad : d^2-d+1=0 := by linear_combination d*tr - ad
  change (d^2)^3 = 1 ∧ d^2 ≠ 1
  constructor
  · linear_combination (d^3-1)*(d+1)*quad
  · intro bad
    have two : d = 2 := by linear_combination bad - quad
    rw [two] at bad
    have zero : ((3:ℕ):ZMod r)=0 := by linear_combination bad
    exact away ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide : Nat.Prime 3)).mp
      ((ZMod.natCast_eq_zero_iff 3 r).mp zero))

/-- If the branch orders are multiples of three and invariant under a
nontrivial cubic rotation, their sum away from the unshifted branch is a multiple of nine. -/
theorem nine_dvd_branch_sum {r : ℕ} [Fact r.Prime] (u : ZMod r) (cube : u^3=1) (nontriv : u ≠ 1)
    (e : ZMod r → ℤ) (inside : ∀ j, (3:ℤ) ∣ e j) (orbit : ∀ j, e j = e (j*u)) :
    (9:ℤ) ∣ (∑ j, e j) - e 0 := by
  classical
  have nu : u ≠ 0 := by rintro rfl; simp at cube
  have cyc (j : ZMod r) : j*u*u*u = j := by calc
    j*u*u*u = j*u^3 := by ring
    _ = j := by rw [cube,mul_one]
  have calcSum (S : Finset (ZMod r)) : 0 ∉ S → (∀ i ∈ S, i*u ∈ S) → (9:ℤ) ∣ ∑ i ∈ S, e i := by
    induction S using Finset.strongInductionOn
    case _ S ih =>
      intro zero closed
      by_cases has : S.Nonempty
      · obtain ⟨i,hi⟩ := has
        have nz : i ≠ 0 := fun eqn ↦ zero (eqn ▸ hi)
        have n01 : i ≠ i*u := fun eqn ↦ nontriv (mul_left_cancel₀ nz ((mul_one i).trans eqn)).symm
        have n12 : i*u ≠ i*u*u := fun eqn ↦ n01 (mul_right_cancel₀ nu eqn)
        have n02 : i ≠ i*u*u := fun eqn ↦ n01 ((congrArg (fun x ↦ x*u) eqn).trans (cyc i)).symm
        let O : Finset (ZMod r) := {i,i*u,i*u*u}
        have sub : O ⊆ S := by
          intro j hj
          rcases (show j=i ∨ j=i*u ∨ j=i*u*u by simpa [O] using hj) with rfl | rfl | rfl
          · exact hi
          · exact closed i hi
          · exact closed _ (closed i hi)
        have rot : ∀ j ∈ O, j*u ∈ O := by
          intro j hj
          rcases (show j=i ∨ j=i*u ∨ j=i*u*u by simpa [O] using hj) with rfl | rfl | rfl <;> simp [O,cyc]
        have smaller := ih (S \ O) (Finset.sdiff_ssubset sub ⟨i,by simp [O]⟩)
          (fun h ↦ zero (Finset.mem_sdiff.mp h).1) (fun j hj ↦ Finset.mem_sdiff.mpr
            ⟨closed _ (Finset.mem_sdiff.mp hj).1,fun t ↦ (Finset.mem_sdiff.mp hj).2
              ((cyc j) ▸ rot _ (rot _ t))⟩)
        obtain ⟨q,hq⟩ := inside i
        have nine : (9:ℤ) ∣ ∑ j ∈ O, e j := by
          refine ⟨q,?_⟩
          simp [O,n01,n12,n02,← orbit i,← orbit (i*u),hq]
          ring
        rw [← Finset.sum_sdiff sub]
        exact dvd_add smaller nine
      · simp [Finset.not_nonempty_iff_eq_empty.mp has]
  have all := calcSum (Finset.univ.erase 0) (by simp) (fun j hj ↦ by
    simpa only [Finset.mem_erase,Finset.mem_univ,true_and,and_true] using
      mul_ne_zero (Finset.ne_of_mem_erase hj) nu)
  rw [← Finset.sum_erase_add Finset.univ e (Finset.mem_univ (0:ZMod r)),add_sub_cancel_right]
  exact all

end OggCES.J0.CubicDescent

