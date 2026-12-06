module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-! Topological graphs with locally enumerated finite fibers. -/

@[expose] public section
noncomputable section

namespace OggCES.FiniteSheetGraph
open Filter Function
open scoped Topology
universe u v w
variable {X : Type u} {V : Type v} [TopologicalSpace X] [TopologicalSpace V] [T2Space V]

abbrev Graph (Q : X → Set V) := {p : X × V // p.2 ∈ Q p.1}

def projection (Q : X → Set V) (p : Graph Q) : X := p.val.1

/-- A continuous selection from finitely many distinct branches agrees
locally with the branch it selects at the base point. -/
theorem section_matches {I : Type w} [Finite I] {F : I → X → V} {s : X → V} {x : X}
    (hs : ContinuousAt s x) (hF : ∀ i, ContinuousAt (F i) x)
    (hi : Injective (fun i ↦ F i x))
    (hits : ∀ᶠ y in 𝓝 x, s y ∈ Set.range (fun i ↦ F i y))
    (i : I) (hx : s x = F i x) :
    s =ᶠ[𝓝 x] F i := by
  have separated (j : I) : ∀ᶠ y in 𝓝 x, j ≠ i → s y ≠ F j y := by
    by_cases e : j = i
    · simp [e]
    · have ne : s x ≠ F j x := fun eq ↦ e (hi (eq.symm.trans hx))
      exact ((hs.ne_iff_eventually_ne (hF j)).mp ne).mono fun _ h _ ↦ h
  filter_upwards [hits,(Filter.eventually_all).mpr separated] with y hy h
  obtain ⟨j,hj⟩ := hy
  have eq : j = i := Classical.byContradiction fun ne ↦ h j ne hj.symm
  exact eq ▸ hj.symm

/-- Every graph locally given by finitely many distinct continuous
branches is a covering over those base points. -/
theorem coveringOn (Q : X → Set V) (U : Set X)
    (sheets : ∀ x ∈ U, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ (I : Type w) (_ : Fintype I) (F : I → X → V),
        (∀ i, ContinuousOn (F i) W) ∧ ∀ y ∈ W,
          Injective (fun i ↦ F i y) ∧ Set.range (fun i ↦ F i y) = Q y) :
    IsCoveringMapOn (projection Q) U := by
  classical
  intro x hx
  obtain ⟨W,op,hx,I,fi,F,con,data⟩ := sheets x hx
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  let S := projection Q ⁻¹' W
  let pi (z : S) : W := ⟨z.val.val.1,z.property⟩
  let val (z : S) : V := z.val.val.2
  have cp : Continuous pi := (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have cv : Continuous val := continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have cF (i : I) : Continuous (fun z : W ↦ F i z.val) :=
    continuousOn_iff_continuous_domRestrict.mp (con i)
  have fiber (z : S) : ∃ i : I, F i (pi z).val = val z := by
    apply (show val z ∈ Set.range (fun i ↦ F i (pi z).val) from ?_)
    rw [(data (pi z).val z.property).2]
    exact z.val.property
  let idx (z : S) := (fiber z).choose
  have idxF (z : S) : F (idx z) (pi z).val = val z := (fiber z).choose_spec
  have unique (z : S) (i : I) (e : F i (pi z).val = val z) : i = idx z :=
    (data _ z.property).1 (e.trans (idxF z).symm)
  have cidx : Continuous idx := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rw [ContinuousAt,nhds_discrete I,tendsto_pure]
    have same := section_matches (F := fun i y ↦ F i (pi y).val) cv.continuousAt
      (fun i ↦ ((cF i).comp cp).continuousAt) (data _ z.property).1
      (.of_forall fiber) (idx z) (idxF z).symm
    exact same.mono fun y e ↦ (unique y (idx z) e.symm).symm
  let branch (z : W) (i : I) : S :=
    ⟨⟨(z.val,F i z.val),by rw [← (data z.val z.property).2]; exact Set.mem_range_self i⟩,z.property⟩
  have cb (i : I) : Continuous (fun z : W ↦ branch z i) :=
    ((continuous_subtypeVal.prodMk (cF i)).subtype_mk _).subtype_mk _
  let e : S ≃ₜ W × I := {
    toFun z := (pi z,idx z)
    invFun p := branch p.1 p.2
    left_inv z := Subtype.ext (Subtype.ext (Prod.ext rfl (idxF z)))
    right_inv p := Prod.ext rfl (unique (branch p.1 p.2) p.2 rfl).symm
    continuous_toFun := cp.prodMk cidx
    continuous_invFun := continuous_iff_continuousAt.mpr fun p ↦
      continuousAt_prod_of_discrete_right.mpr (cb p.2).continuousAt }
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
  exact ⟨inferInstance,W,hx,op,op.preimage (continuous_fst.comp continuous_subtypeVal),e,fun _ ↦ rfl⟩

end OggCES.FiniteSheetGraph
