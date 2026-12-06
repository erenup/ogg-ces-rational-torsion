module
public import OggCES.CDTPolygonInverseCharts
/-! Normalization at zero and avoidance of the omitted values by the actual folded inverse. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Set Filter Metric Complex
open scoped Topology ComplexConjugate

theorem polygonInverse_zero {N : ℕ} (h : 2≤N) : polygonInverse N h 0=0 := by
  have deg : 0≤polygonAngle N := div_nonneg Real.pi_pos.le (Nat.cast_nonneg _)
  have cl : (0:ℂ)∈closure (openTriangle N) := by
    simpa only [ofReal_zero,zero_mul] using polar_triangle_closure h (r:=0) (s:=0) le_rfl zero_lt_one le_rfl deg
      (by simp [sidePower])
  obtain ⟨F,_,fv,_,ag⟩ := closedInverse_origin h
  have z := (ag.self_of_nhdsWithin cl).symm.trans fv
  simp [polygonInverse,foldedInverse,radial,z,oriented]

/-- A full neighborhood of zero lies in the central polygon and uses a
single genuine analytic inverse germ of Schwarz's developing map. -/
theorem polygonInverse_origin {N : ℕ} (h : 2≤N) :
    UnramifiedAt (polygonInverse N h) 0 ∧ polygonInverse N h 0=0 ∧
    HasStrictDerivAt (polygonInverse N h) (scale N:ℂ) 0 ∧ ‖deriv (polygonInverse N h) 0‖=scale N := by
  classical
  obtain ⟨F,ha,fv,df,ag,eqv⟩ := closedInverse_origin_equivariant h
  have core : ∀ᶠ z in 𝓝 (0:ℂ), (regularMirrors (2*N) (by omega)).Core z := by
    apply eventually_all.mpr
    intro i
    have pos : 0<sidePower (regularCenter (2*N) i) 0 := by simp [sidePower]
    have co : Continuous (sidePower (regularCenter (2*N) i)) := by unfold sidePower;fun_prop
    exact (co.continuousAt.tendsto.eventually_const_lt pos).mono fun _ p ↦ p.not_gt
  have all : ∀ᶠ w in 𝓝 (0:ℂ), ∀ i : SectorIndex N, w∈angularCell i → F w=polygonInverse N h w := by
    apply eventually_all.mpr
    intro i
    let a := sectorPhase i
    let b := i.2
    let v := angularBack a b
    have na : a≠0 := Complex.exp_ne_zero _
    have pa : a^N=1 := circlePoint_full_turn (by omega) _
    have zero : v 0=0 := by cases bb : i.2 <;> simp [v,b,angularBack,oriented,bb]
    have cv : Tendsto v (𝓝 0) (𝓝 0) := by
      have vt : Tendsto v (𝓝 0) (𝓝 (v 0)) := (angularBack_continuous a b).tendsto 0
      rwa [zero] at vt
    have eqn : ∀ᶠ z in 𝓝 (0:ℂ), F (angularMap a b z)=angularMap a b (F z) := eqv a pa b
    filter_upwards [core,ball_mem_nhds (0:ℂ) one_pos,cv.eventually eqn,cv.eventually (eventually_nhdsWithin_iff.mp ag)] with w cw hw equ agr
    intro cell
    by_cases non : w=0
    · simpa only [non,polygonInverse_zero h] using fv
    · have sm := mem_ball_zero_iff.mp hw
      have back := cell_back_triangle h i sm cw cell
      have id : angularMap a b (v w)=w := angular_right na b w
      change F (angularMap a b (v w))=angularMap a b (F (v w)) at equ
      rw [id,agr back] at equ
      exact equ.trans (polygonInverse_cell h i non sm cell).symm
  have near : F=ᶠ[𝓝 (0:ℂ)] polygonInverse N h := all.mono fun w next ↦ by
    obtain ⟨i,hi⟩ := exists_angularCell (show 0<N by omega) w
    exact next i hi
  have deriv : HasStrictDerivAt (polygonInverse N h) (scale N:ℂ) 0 := df.congr_of_eventuallyEq near
  have norm := deriv.hasDerivAt.deriv
  refine ⟨⟨ha.congr near,norm ▸ Complex.ofReal_ne_zero.mpr (scale_pos h).ne'⟩,polygonInverse_zero h,deriv,?_⟩
  rw [norm,Complex.norm_real,Real.norm_of_nonneg (scale_pos h).le]

theorem polygonInverse_avoids {N : ℕ} (h : 2≤N) (w : ℂ) (sm : ‖w‖<1)
    (core : (regularMirrors (2*N) (by omega)).Core w) : polygonInverse N h w^N≠1 := by
  by_cases zero : w=0
  · simp [zero,polygonInverse_zero h,show N≠0 by omega]
  obtain ⟨i,ci⟩ := exists_angularCell (show 0<N by omega) w
  let a := sectorPhase i
  let b := i.2
  let v := angularBack a b w
  have na : a≠0 := Complex.exp_ne_zero _
  have pa : a^N=1 := circlePoint_full_turn (by omega) _
  have vn : ‖v‖=‖w‖ := (norm_angularMap (a:=a) (norm_circlePoint _) b v).symm.trans
    (congrArg norm (angular_right na b w))
  obtain ⟨F,_,_,avo,same,_⟩ := closedInverse_analytic_chart h (vn ▸ sm) (cell_back_triangle h i sm core ci)
  change F v=closedInverse N v at same
  rw [polygonInverse_cell h i zero sm ci]
  change (a*oriented b (closedInverse N v))^N≠1
  rw [mul_pow,pa,one_mul,←same]
  cases b
  · exact avo
  · change (conj (F v))^N≠1
    rw [←map_pow]
    exact fun bad ↦ avo ((starRingEnd ℂ).injective (bad.trans (map_one _).symm))
end OggCES.CDT.Schwarz
