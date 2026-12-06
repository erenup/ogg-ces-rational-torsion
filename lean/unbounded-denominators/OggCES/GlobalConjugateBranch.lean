module

public import OggCES.AnalyticRootContinuation
public import OggCES.ArchOrbitInitialGerm
public import OggCES.ContinuationModularity

/-! The coefficient conjugate of an actual weight-zero weak modular form
extends from its Fourier germ to a finite-index weak modular form on ℍ. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.ArchConvergence

open Filter Set Function UpperHalfPlane Polynomial TraceCongruence WeakOrbit
open scoped Topology MatrixGroups Manifold Polynomial

theorem global_conjugate_germ {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (ι σ : K →ₐ[ℚ] ℂ) {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {w : SL(2,ℤ) → ℕ}
    (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w) {h : ℕ} (hh : 0 < h)
    (a : ℕ → K) (expan : Expansion h (ι ∘ a) f) :
    let A := diskSum (PowerSeries.mk (σ ∘ a))
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ A (Metric.ball 0 r) ∧
      (∀ z : ℍ, ‖Periodic.qParam h z‖ < r →
        HasSum (fun n : ℕ ↦ σ (a n)*(Periodic.qParam h z)^n) (A (Periodic.qParam h z))) ∧
      ∃ (z₀ : ℍ) (F : ℍ → ℂ) (Δ : Subgroup SL(2,ℤ)) (v : SL(2,ℤ) → ℕ),
        ‖Periodic.qParam h z₀‖ < r ∧ Δ.FiniteIndex ∧ (∀ g, 0 < v g) ∧ F ∈ weakForms Δ 0 v ∧
        F ∘ ofComplex =ᶠ[𝓝 (z₀:ℂ)] A ∘ Periodic.qParam h := by
  classical
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  intro A
  obtain ⟨s,hs⟩ := embedding_automorphism ι σ
  obtain ⟨P,mon,orbit,charts⟩ := conjugate_orbit_charts hw hf
  obtain ⟨r,hr,an,sums⟩ := conjugate_fourier_germ hf hh expan P mon orbit s.toRingEquiv
  have eqCoeff : s.toRingEquiv ∘ (ι ∘ a) = σ ∘ a := funext fun n ↦ hs (a n)
  rw [eqCoeff] at an sums
  let Q := P.map (mapRingHom s.toRingEquiv.toRingHom)
  let roots (t : ℂ) := {b : ℂ | (Q.map (evalRingHom (analyticJ (ofComplex t)))).IsRoot b}
  have split := AnalyticRootJets.splits_of_factors (charts s.toRingEquiv)
  have tq : Tendsto (fun z : ℍ ↦ Periodic.qParam h z) atImInfty (𝓝 (0:ℂ)) :=
    ((Periodic.qParam_tendsto (by exact_mod_cast hh : 0 < (h:ℝ))).comp tendsto_coe_atImInfty).mono_right nhdsWithin_le_nhds
  obtain ⟨z,hz⟩ := (tq.eventually (Metric.ball_mem_nhds (0:ℂ) hr)).exists
  have holq : AnalyticAt ℂ (Periodic.qParam (h:ℝ)) (z:ℂ) := Periodic.differentiable_qParam.analyticAt _
  have init : AnalyticAt ℂ (A ∘ Periodic.qParam h) (z:ℂ) := (an _ hz).comp holq
  have valid : ∀ᶠ t in 𝓝 (z:ℂ), (A ∘ Periodic.qParam h) t ∈ roots t := by
    filter_upwards [holq.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hz),
      isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with t ht hu
    let u : ℍ := ⟨t,hu⟩
    have hq : ‖Periodic.qParam h u‖ < r := mem_ball_zero_iff.mp ht
    change (Q.map (evalRingHom (analyticJ (ofComplex t)))).IsRoot (A (Periodic.qParam h t))
    rw [ofComplex_apply_of_im_pos hu]
    exact (sums u hq).2
  obtain ⟨F,hol,eqn,germ⟩ := AnalyticRootJets.global_branch roots split init valid
  have modEq (u : ℍ) : (Q.map (evalRingHom (analyticJ u))).eval (F u) = 0 := by
    simpa only [roots,Set.mem_ofPred_eq,ofComplex_apply,IsRoot] using eqn u
  obtain ⟨Δ,v,fi,hv,weak⟩ := AlgebraicContinuation.weakForm_of_continuation (mon.map _) hol modEq
  refine ⟨r,hr,an,fun y hy ↦ ?_,z,F,Δ,v,mem_ball_zero_iff.mp hz,fi,hv,weak,germ⟩
  simpa only [RingEquiv.coe_toRingHom,AlgEquiv.coe_toRingEquiv,Function.comp_apply,hs] using (sums y hy).1

end OggCES.J0.ArchConvergence

