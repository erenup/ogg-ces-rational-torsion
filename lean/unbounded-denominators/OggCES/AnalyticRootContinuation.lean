module

public import OggCES.AnalyticRootJets
public import OggCES.FiniteSheetGraph
public import OggCES.ArchOrbitLocalCoordinates
public import Mathlib.Topology.Homotopy.Lifting

/-! Unramified analytic continuation on the entire upper half-plane.
Sheets are distinguished by germs even where their values coincide. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.AnalyticRootJets
open Filter Set Function UpperHalfPlane Polynomial
open scoped Topology Manifold Polynomial

def SplitsLocally (Q : ℂ → Set ℂ) : Prop :=
  ∀ z : ℍ, ∃ (r : ℝ), 0 < r ∧ ∃ (I : Type) (_ : Fintype I) (B : I → ℂ → ℂ),
    (∀ i, AnalyticOnNhd ℂ (B i) (Metric.ball (z:ℂ) r)) ∧
    ∀ t ∈ Metric.ball (z:ℂ) r, Set.range (fun i ↦ B i t) = Q t

/-- Pointwise full local linear factorizations yield the required analytic
disk charts even at special fibers with repeated roots. -/
theorem splits_of_factors {P : ℂ → ℂ[X]} {I : Type} [Fintype I]
    (data : ∀ z : ℍ, ∃ B : I → ℂ → ℂ, (∀ i, AnalyticAt ℂ (B i) (z:ℂ)) ∧
      ∀ᶠ w in 𝓝 (z:ℂ), P w = ∏ i, (X - C (B i w))) :
    SplitsLocally (fun w ↦ {v | (P w).IsRoot v}) := by
  intro z
  obtain ⟨B,hol,fac⟩ := data z
  obtain ⟨r,hr,all⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all.mpr (fun i ↦ (hol i).eventually_analyticAt)).and fac)
  refine ⟨r,hr,I,inferInstance,B,fun i w hw ↦ (all hw).1 i,fun w hw ↦ ?_⟩
  ext v
  simp only [Set.mem_range,Set.mem_ofPred_eq,IsRoot,(all hw).2,eval_prod,eval_sub,eval_X,eval_C,
    Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]
  exact exists_congr fun _ ↦ eq_comm

/-- Every specified local solution extends to a global holomorphic solution
on ℍ, with its original germ preserved rather than only its value. -/
theorem global_branch (Q : ℂ → Set ℂ) (data : SplitsLocally Q) {z₀ : ℍ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (z₀:ℂ)) (valid : ∀ᶠ t in 𝓝 (z₀:ℂ), f t ∈ Q t) :
    ∃ F : ℍ → ℂ, MDiff F ∧ (∀ z : ℍ, F z ∈ Q z) ∧ F ∘ ofComplex =ᶠ[𝓝 (z₀:ℂ)] f := by
  classical
  let U : Set ℂ := {w | 0 < w.im}
  have cov : IsCoveringMapOn (FiniteSheetGraph.projection (fiber Q)) U := by
    apply FiniteSheetGraph.coveringOn
    intro w hw
    obtain ⟨r,hr,I,fi,B,hol,values⟩ := data ⟨w,hw⟩
    obtain ⟨J,fj,G,an,all⟩ := disk_sheets Q hr B hol values
    exact ⟨Metric.ball w r,Metric.isOpen_ball,Metric.mem_ball_self hr,J,fj,fun j ↦ jet (G j),
      fun j ↦ jet_continuousOn (an j),all⟩
  let p₀ : FiniteSheetGraph.Graph (fiber Q) := ⟨((z₀:ℂ),jet f z₀),f,hf,valid,rfl⟩
  let inclusion : C(ℍ,ℂ) := ⟨fun z ↦ (z:ℂ),continuous_coe⟩
  obtain ⟨S,⟨initial,base⟩,_⟩ := cov.existsUnique_continuousMap_lifts inclusion (a₀ := z₀) (e₀ := p₀) rfl (fun z ↦ z.im_pos)
  let V (w : ℂ) := (S (ofComplex w)).val.2
  let F (z : ℍ) := (S z).val.2 0
  have atF (z : ℍ) : V (z:ℂ) 0 = F z := by simp [V,F]
  have above (z : ℍ) : (S z).val.1 = z := congrFun base z
  have inside (w : ℂ) (hw : w ∈ U) : V w ∈ fiber Q w := by
    have a := (S (ofComplex w)).property
    have eqn : (S (ofComplex w)).val.1 = w := (above _).trans (congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hw))
    rw [eqn] at a
    exact a
  have localChart (z : ℍ) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (z:ℂ) ∧ V =ᶠ[𝓝 (z:ℂ)] jet g := by
    obtain ⟨r,hr,I,fi,B,hol,values⟩ := data z
    obtain ⟨J,fj,G,an,all⟩ := disk_sheets Q hr B hol values
    have hz : (z:ℂ) ∈ Metric.ball (z:ℂ) r := Metric.mem_ball_self hr
    have hits : ∀ᶠ w in 𝓝 (z:ℂ), V w ∈ Set.range (fun j ↦ jet (G j) w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz,isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw hu
      rw [(all w hw).2]
      exact inside w hu
    obtain ⟨j,ej⟩ := hits.self_of_nhds
    have cv : ContinuousAt V (z:ℂ) :=
      (continuous_snd.comp (continuous_subtypeVal.comp S.continuous)).continuousAt.comp
        (mdifferentiableAt_ofComplex z.im_pos).continuousAt
    refine ⟨G j,an j _ hz,FiniteSheetGraph.section_matches cv (fun j ↦ ?_) (all _ hz).1 hits j ej.symm⟩
    exact (jet_continuousOn (an j) _ hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)
  have jetF (z : ℍ) : AnalyticAt ℂ (F ∘ ofComplex) (z:ℂ) ∧ jet (F ∘ ofComplex) z = V z := by
    obtain ⟨g,an,eg⟩ := localChart z
    have e : F ∘ ofComplex =ᶠ[𝓝 (z:ℂ)] g := eg.mono fun w ew ↦ by
      have a := congrFun ew 0
      simpa only [V,F,jet,iteratedDeriv_zero,Function.comp_apply] using a
    exact ⟨an.congr e.symm, ((jet_eq_iff (an.congr e.symm) an).mpr e).trans (eg.eq_of_nhds).symm⟩
  refine ⟨F,mdifferentiable_iff.mpr (fun w hw ↦ (jetF ⟨w,hw⟩).1.differentiableAt.differentiableWithinAt),?_,?_⟩
  · intro z
    obtain ⟨g,_,hg,eg⟩ := inside z z.im_pos
    have eq0 := congrFun eg 0
    rw [← atF]
    simpa only [← eq0,jet,iteratedDeriv_zero] using hg.self_of_nhds
  · apply (jet_eq_iff (jetF z₀).1 hf).mp
    rw [(jetF z₀).2]
    change (S (ofComplex (z₀:ℂ))).val.2 = _
    rw [ofComplex_apply,initial]

end OggCES.J0.AnalyticRootJets

