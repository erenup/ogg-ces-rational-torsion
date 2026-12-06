module
public import OggCES.AnalyticRootJets
public import OggCES.FiniteSheetGraph
public import Mathlib.Topology.Homotopy.Lifting

/-! Analytic continuation of a specified germ across coincident root values
on any simply connected open subset of the complex plane. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.AnalyticRootJets
open Filter Set Function Metric
open scoped Topology

/-- Finite holomorphic branches represent all allowed values locally.
Two listed functions may have the same value or the same germ. -/
def HasLocalBranches (Q : ℂ → Set ℂ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ∃ (I : Type) (_ : Fintype I) (B : I → ℂ → ℂ),
    (∀ i, AnalyticAt ℂ (B i) z) ∧ ∀ᶠ w in 𝓝 z, range (fun i ↦ B i w) = Q w

private theorem sheets_near {Q : ℂ → Set ℂ} {U : Set ℂ} (split : HasLocalBranches Q U)
    {z : ℂ} (hz : z ∈ U) :
    ∃ (r : ℝ), 0<r ∧ ∃ (I : Type) (_ : Fintype I) (B : I → ℂ → ℂ),
      (∀ i, AnalyticOnNhd ℂ (B i) (ball z r)) ∧
      ∀ t ∈ ball z r, Injective (fun i ↦ jet (B i) t) ∧
        range (fun i ↦ jet (B i) t) = fiber Q t := by
  obtain ⟨I,fi,B,hol,e⟩ := split z hz
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp ((eventually_all.mpr (fun i ↦ (hol i).eventually_analyticAt)).and e)
  exact ⟨r,hr,disk_sheets Q hr B (fun i t ht ↦ (near ht).1 i) (fun _ ht ↦ (near ht).2)⟩

theorem HasLocalBranches.pullback {Q : ℂ → Set ℂ} {U V : Set ℂ} (h : HasLocalBranches Q U)
    {p : ℂ → ℂ} (hol : AnalyticOnNhd ℂ p V) (m : MapsTo p V U) :
    HasLocalBranches (Q ∘ p) V := by
  intro z hz
  obtain ⟨I,fi,B,an,eqn⟩ := h _ (m hz)
  exact ⟨I,fi,fun i ↦ B i ∘ p,fun i ↦ (an i).comp (hol _ hz),
    (hol _ hz).continuousAt.tendsto.eventually eqn⟩

theorem global_branch_on {Q : ℂ → Set ℂ} {U : Set ℂ} (op : IsOpen U)
    (sc : IsSimplyConnected U) (split : HasLocalBranches Q U)
    {b : ℂ} (hb : b ∈ U) {f : ℂ → ℂ} (af : AnalyticAt ℂ f b)
    (valid : ∀ᶠ w in 𝓝 b, f w ∈ Q w) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ (∀ z ∈ U, G z ∈ Q z) ∧ G =ᶠ[𝓝 b] f := by
  classical
  let : SimplyConnectedSpace U := sc
  let : LocallyPathConnectedSpace U := op.locallyPathConnectedSpace
  have cov : IsCoveringMapOn (FiniteSheetGraph.projection (fiber Q)) U := by
    apply FiniteSheetGraph.coveringOn
    intro z hz
    obtain ⟨r,rp,I,fi,B,hol,eqn⟩ := sheets_near split hz
    exact ⟨ball z r,isOpen_ball,mem_ball_self rp,I,fi,fun i ↦ jet (B i),
      fun i ↦ jet_continuousOn (hol i),eqn⟩
  let p₀ : FiniteSheetGraph.Graph (fiber Q) := ⟨(b,jet f b),f,af,valid,rfl⟩
  let inc : C(U,ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩
  obtain ⟨S,⟨initial,base⟩,_⟩ := cov.existsUnique_continuousMap_lifts inc
    (a₀ := ⟨b,hb⟩) (e₀ := p₀) rfl (fun w ↦ w.property)
  let V (z : ℂ) : ℕ → ℂ := if hz : z ∈ U then (S ⟨z,hz⟩).val.2 else 0
  have cv : ContinuousOn V U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    simpa [V,Set.restrict,Function.comp_def] using
      (continuous_snd.comp (continuous_subtypeVal.comp S.continuous))
  have atV (z : ℂ) (hz : z ∈ U) : V z ∈ fiber Q z := by
    have hp := (S ⟨z,hz⟩).property
    have eqn : (S ⟨z,hz⟩).val.1 = z := congrFun base ⟨z,hz⟩
    simpa only [V,dite_eq_left hz,eqn] using hp
  let G (z : ℂ) := V z 0
  have localG (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ G z ∧ jet G z = V z := by
    obtain ⟨r,rp,I,fi,B,hol,eqn⟩ := sheets_near split hz
    have center : z ∈ ball z r := mem_ball_self rp
    have hits : ∀ᶠ w in 𝓝 z, V w ∈ range (fun i ↦ jet (B i) w) := by
      filter_upwards [ball_mem_nhds z rp,op.mem_nhds hz] with w hw hu
      rw [(eqn _ hw).2]
      exact atV w hu
    obtain ⟨i,hi⟩ := hits.self_of_nhds
    have eqJet : V =ᶠ[𝓝 z] jet (B i) := FiniteSheetGraph.section_matches
      ((cv z hz).continuousAt (op.mem_nhds hz)) (fun j ↦
        (jet_continuousOn (hol j) z center).continuousAt (ball_mem_nhds z rp))
        (eqn z center).1 hits i hi.symm
    have eqG : G =ᶠ[𝓝 z] B i := eqJet.mono fun w ew ↦ by
      simpa only [G,jet,iteratedDeriv_zero] using congrFun ew 0
    have a := (hol i z center).congr eqG.symm
    exact ⟨a,((jet_eq_iff a (hol i z center)).mpr eqG).trans eqJet.self_of_nhds.symm⟩
  refine ⟨G,fun z hz ↦ (localG z hz).1,?_,?_⟩
  · intro z hz
    obtain ⟨g,_,hg,e⟩ := atV z hz
    simpa only [G,← e,jet,iteratedDeriv_zero] using hg.self_of_nhds
  · apply (jet_eq_iff (localG b hb).1 af).mp
    rw [(localG b hb).2]
    simp [V,hb,initial,p₀]

end OggCES.J0.AnalyticRootJets
