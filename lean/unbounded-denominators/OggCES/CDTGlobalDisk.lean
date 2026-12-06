module
public import OggCES.CDTPolygonArcCharts
public import OggCES.CDTPolygonOrigin

/-! The normalized Schwarz map on the whole unit disk for the punctured plane. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex Filter Set Metric
open scoped ComplexConjugate Topology

theorem global_disk_normalized {N : ℕ} (h : 2≤N) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧ F 0=0 ∧
      (∀ z∈ball 0 1, deriv F z≠0) ∧ HasStrictDerivAt F (scale N:ℂ) 0 ∧
      ∀ z∈ball 0 1, F z^N≠1 := by
  obtain ⟨reg,zero,df,sl⟩ := polygonInverse_origin h
  obtain ⟨F,an,fzero,et,_,av,same⟩ := disk_map_of_polygon_inverse_germ h (polygonInverse N h)
    (sidePhase h) (sidePhase_power h) zero sl.ge (polygonInverse_avoids h) (by
      intro z sm core
      by_cases zz : z=0
      · subst z
        refine ⟨polygonInverse N h,reg,?_⟩
        have pos : ∀ᶠ w in 𝓝 (0:ℂ), ∀ i : Fin (2*N), 0<sidePower (regularCenter (2*N) i) w := by
          apply eventually_all.mpr
          intro i
          have p : 0<sidePower (regularCenter (2*N) i) 0 := by simp [sidePower]
          have co : Continuous (sidePower (regularCenter (2*N) i)) := by unfold sidePower; fun_prop
          exact co.continuousAt.tendsto.eventually_const_lt p
        exact pos.mono fun w hw ↦ ⟨fun _ ↦ rfl, fun i bad ↦ ((hw i).not_gt bad).elim⟩
      · exact polygon_side_charts h sm zz core)
  exact ⟨F,an,fzero,et,df.congr_of_eventuallyEq same.symm,av⟩

theorem global_disk (N : ℕ) (h : 2≤N) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧ F 0=0 ∧
      (∀ z∈ball 0 1, deriv F z≠0) ∧ scale N≤‖deriv F 0‖ ∧ ∀ z∈ball 0 1, F z^N≠1 := by
  obtain ⟨F,an,fzero,et,df,av⟩ := global_disk_normalized h
  refine ⟨F,an,fzero,et,?_,av⟩
  rw [df.hasDerivAt.deriv,Complex.norm_real,Real.norm_of_nonneg (scale_pos h).le]

end OggCES.CDT.Schwarz
