module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Logic.Relation

/-! Finite termination of reflection into a central region of the unit
disk. The bound comes from compact subsets of successive distinct caps. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Set Metric

structure DiskMirrors (I : Type*) where
  cap : I → Set ℂ
  active : I → Set ℂ
  reflect : I → ℂ → ℂ
  active_subset : ∀ i, active i ⊆ cap i
  closed_cap : ∀ i r, r<1 → IsClosed (closedBall 0 r ∩ cap i)
  continuous_reflect : ∀ i, ContinuousOn (reflect i) (ball 0 1)
  decrease : ∀ i z, ‖z‖<1 → z ∈ cap i → ‖reflect i z‖≤‖z‖
  fixed_of_norm_eq : ∀ i z, ‖z‖<1 → z ∈ cap i → ‖reflect i z‖=‖z‖ → reflect i z=z
  disjoint_cap : ∀ i j, i≠j → ∀ z, ‖z‖<1 → z ∈ cap i → z ∉ cap j
  leaves_active : ∀ i z, ‖z‖<1 → z ∈ active i → reflect i z ∉ active i

namespace DiskMirrors
variable {I : Type*} [Fintype I] (D : DiskMirrors I)

def Step (z w : ℂ) : Prop := ∃ i, z ∈ D.active i ∧ w=D.reflect i z

/-- On each compact subdisk two consecutive active reflections force a
uniform positive drop in norm at the first step. -/
theorem two_step_drop {r : ℝ} (hr : r<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ i j z, i≠j → ‖z‖≤r → z∈D.cap i → D.reflect i z∈D.cap j →
      δ ≤ ‖z‖-‖D.reflect i z‖ := by
  classical
  let K (i : I) := closedBall (0:ℂ) r ∩ D.cap i
  have disk (i : I) : K i ⊆ ball 0 1 := fun z hz ↦ mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans_lt hr)
  have pair (p : I×I) : ∃ δ : ℝ, 0<δ ∧ ∀ z, p.1≠p.2 → z∈K p.1 → D.reflect p.1 z ∈ K p.2 →
      δ≤‖z‖-‖D.reflect p.1 z‖ := by
    by_cases e : p.1=p.2
    · exact ⟨1,one_pos,fun _ h ↦ (h e).elim⟩
    let S := K p.1 ∩ D.reflect p.1 ⁻¹' K p.2
    have cl : IsClosed S := ((D.continuous_reflect p.1).mono (disk _)).preimage_isClosed_of_isClosed
      (D.closed_cap _ r hr) (D.closed_cap _ r hr)
    have cpt : IsCompact S := (isCompact_closedBall (0:ℂ) r).of_isClosed_subset cl (fun _ h ↦ h.1.1)
    have cin : S ⊆ ball 0 1 := fun _ hz ↦ disk _ hz.1
    obtain ⟨δ,dp,drop⟩ := cpt.exists_forall_le' (f:=fun z ↦ ‖z‖-‖D.reflect p.1 z‖)
      (continuous_norm.continuousOn.sub (((D.continuous_reflect _).mono cin).norm)) (a:=0) (by
        intro z hz
        have small := mem_ball_zero_iff.mp (cin hz)
        apply sub_pos.mpr
        apply lt_of_le_of_ne (D.decrease _ _ small hz.1.2)
        intro eqn
        have fixed := D.fixed_of_norm_eq _ _ small hz.1.2 eqn
        exact D.disjoint_cap _ _ e z small hz.1.2 (fixed ▸ hz.2.2))
    exact ⟨δ,dp,fun z _ a b ↦ drop z ⟨a,b⟩⟩
  choose d hd he using pair
  let bounds := insert (1:ℝ) (Finset.univ.image d)
  have ne : bounds.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨bounds.min' ne,?_,?_⟩
  · have mem := bounds.min'_mem ne
    rcases Finset.mem_insert.mp mem with one|img
    · rw [one]; exact one_pos
    · obtain ⟨p,_,e⟩ := Finset.mem_image.mp img
      rw [← e]; exact hd p
  · intro i j z ij zr ci cj
    have small := zr.trans_lt hr
    apply (bounds.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))).trans
    exact he (i,j) z ij ⟨mem_closedBall_zero_iff.mpr zr,ci⟩
      ⟨mem_closedBall_zero_iff.mpr ((D.decrease _ _ small ci).trans zr),cj⟩

/-- Every point of the open unit disk is carried into the common complement
of the active caps by finitely many allowed reflections. -/
theorem terminates {x : ℂ} (hx : ‖x‖<1) :
    ∃ y : ℂ, Relation.ReflTransGen D.Step x y ∧ ‖y‖≤‖x‖ ∧ ∀ i, y∉D.active i := by
  classical
  obtain ⟨δ,dp,drop⟩ := D.two_step_drop hx
  have run (k : ℕ) : ∀ z : ℂ, ‖z‖≤‖x‖ → ‖z‖ < (k:ℝ)*δ →
      ∃ y, Relation.ReflTransGen D.Step z y ∧ ‖y‖≤‖z‖ ∧ ∀ i, y∉D.active i := by
    induction k with
    | zero => intro z _ h; simp only [Nat.cast_zero,zero_mul] at h; exact (not_lt_of_ge (norm_nonneg z) h).elim
    | succ k ih =>
      intro z zr budget
      by_cases active : ∃ i, z∈D.active i
      · obtain ⟨i,zi⟩ := active
        let v := D.reflect i z
        have small := zr.trans_lt hx
        have vz : ‖v‖≤‖z‖ := D.decrease _ _ small (D.active_subset _ zi)
        have step : D.Step z v := ⟨i,zi,rfl⟩
        by_cases more : ∃ j, v∈D.active j
        · obtain ⟨j,vj⟩ := more
          have ij : i≠j := by rintro rfl; exact D.leaves_active _ _ small zi vj
          have diff := drop i j z ij zr (D.active_subset _ zi) (D.active_subset _ vj)
          change δ≤‖z‖-‖v‖ at diff
          rw [Nat.cast_succ,add_mul,one_mul] at budget
          obtain ⟨y,path,leq,done⟩ := ih v (vz.trans zr) (by linarith)
          exact ⟨y,path.head step,leq.trans vz,done⟩
        · exact ⟨v,Relation.ReflTransGen.single step,vz,by simpa using more⟩
      · exact ⟨z,.refl,le_rfl,by simpa using active⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (‖x‖/δ)
  exact run k x le_rfl ((div_lt_iff₀ dp).mp hk)

end DiskMirrors
end OggCES.CDT.Schwarz

