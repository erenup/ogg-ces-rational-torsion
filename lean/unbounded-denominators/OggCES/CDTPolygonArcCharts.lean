module
public import OggCES.CDTPolygonSides

/-! Unramified germs of the actual folded inverse across each circular
side of the regular ideal polygon. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex Filter Set Metric Function
open scoped ComplexConjugate Topology

def sidePhase {N : ℕ} (h : 2≤N) (j : Fin (2*N)) := (sectorPhase (sideIndex h j))^2

theorem sidePhase_power {N : ℕ} (h : 2≤N) (j : Fin (2*N)) : sidePhase h j^N=1 := by
  rw [sidePhase,← pow_mul,mul_comm,pow_mul,sectorPhase,vertexTurn,circlePoint_full_turn (show 0<N by omega),one_pow]

theorem polygon_arc_germ {N : ℕ} (h : 2≤N) {z : ℂ} (sm : ‖z‖<1)
    (core : (regularMirrors (2*N) (by omega)).Core z) (j : Fin (2*N))
    (edge : sidePower (regularCenter (2*N) j) z=0) :
    ∃ (i : SectorIndex N) (F : ℂ → ℂ), z∈angularCell i ∧ UnramifiedAt F z ∧
      (∀ᶠ w in 𝓝 z, (regularMirrors (2*N) (by omega)).Core w → w∈angularCell i → F w=polygonInverse N h w) ∧
      ∀ᶠ w in 𝓝 z, F (sideReflection (regularCenter (2*N) j) w)=sidePhase h j*conj (F w) := by
  let i := sideIndex h j
  let a := sectorPhase i
  let b := i.2
  let v := angularBack a b z
  have unit : ‖a‖=1 := norm_circlePoint _
  have na : a≠0 := Complex.exp_ne_zero _
  have center : regularCenter (2*N) j=angularMap a b (firstCenter N h) := sideIndex_center h j
  have e := angular_right na b z
  have sz : ‖v‖=‖z‖ := (norm_angularMap unit b v).symm.trans (congrArg norm e)
  have atSide : sidePower (firstCenter N h) v=0 := calc
    _ = sidePower (angularMap a b (firstCenter N h)) (angularMap a b v) := (angular_power unit b _ _).symm
    _ = 0 := by rw [← center,e,edge]
  have sv : ‖v‖<1 := sz.trans_lt sm
  have low := first_side_sector h sv atSide
  obtain ⟨s,ls,ang⟩ := sector_polar_repr h low
  have mem : z∈angularCell i := ⟨s,⟨ls.1.le,ls.2.le⟩,e.symm.trans (congrArg (angularMap a b) (ang.trans (congrArg (radial · s) sz)))⟩
  have nz : z≠0 := by intro zz; simp [zz,sidePower] at edge
  obtain ⟨G,gh,gd,_,agree,reflect⟩ := closedInverse_arc_reflection h sv (cell_back_triangle h i sm core mem) atSide
  let F := fun w ↦ angularMap a b (G (angularBack a b w))
  have back (w : ℂ) : angularBack a b (sideReflection (regularCenter (2*N) j) w)=
      sideReflection (firstCenter N h) (angularBack a b w) := by
    have id := angular_reflect unit b (firstCenter N h) (angularBack a b w)
    rw [← center,angular_right na] at id
    exact (congrArg (angularBack a b) id).trans (angular_left na _ _)
  refine ⟨i,F,mem,unramified_angular na b G ⟨gh,gd⟩,?_,?_⟩
  · have localG := (angularBack_continuous a b).continuousAt.tendsto.eventually (eventually_nhdsWithin_iff.mp agree)
    filter_upwards [localG,eventually_ne_nhds nz,continuous_norm.continuousAt.tendsto.eventually_lt_const sm] with w good non small
    intro cw cellw
    rw [polygonInverse_cell h i non small cellw]
    exact congrArg (angularMap a b) (good (cell_back_triangle h i small cw cellw))
  · filter_upwards [(angularBack_continuous a b).continuousAt.tendsto.eventually reflect] with w law
    dsimp only [F]
    rw [back,law]
    exact angular_flip unit b _

/-- A chart agreeing with the inverse on the central polygon obeys its
specified phase-reflection law at every side through its center. -/
theorem core_chart_side {N : ℕ} (h : 2≤N) {z : ℂ} (sm : ‖z‖<1) (nz : z≠0)
    (core : (regularMirrors (2*N) (by omega)).Core z) (F : ℂ → ℂ) (hf : AnalyticAt ℂ F z)
    (atCore : ∀ᶠ w in 𝓝 z, (regularMirrors (2*N) (by omega)).Core w → F w=polygonInverse N h w)
    (j : Fin (2*N)) (edge : sidePower (regularCenter (2*N) j) z=0) :
    ∀ᶠ w in 𝓝 z, F w=sidePhase h j*conj (F (sideReflection (regularCenter (2*N) j) w)) := by
  obtain ⟨i,G,mem,reg,near,law⟩ := polygon_arc_germ h sm core j edge
  have equal := overlap_germs h nz sm core mem mem hf reg.1 (atCore.mono fun _ hg hc _ ↦ hg hc) near
  let c := regularCenter (2*N) j
  have out := regularCenter_outside (show 3≤2*N by omega) j
  have ne : z-c≠0 := sub_ne_zero.mpr (fun e ↦ (not_lt_of_ge out.le) ((congrArg norm e).symm.trans_lt sm))
  have fixed := side_fixed ne edge
  have cont : Tendsto (sideReflection c) (𝓝 z) (𝓝 z) := by
    have cn := ((regularMirrors (2*N) (by omega)).continuous_reflect j).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr sm))
    simpa only [fixed] using! (show ContinuousAt (sideReflection c) z from cn).tendsto
  have unit : ‖sidePhase h j‖=1 := norm_eq_one_of_pow_eq_one (sidePhase_power h j) (by omega)
  have inv : sidePhase h j*conj (sidePhase h j)=1 := by rw [mul_conj,normSq_eq_norm_sq,unit,one_pow,ofReal_one]
  filter_upwards [equal,cont.eventually equal,law] with w eqn reflected flip
  rw [eqn,reflected,flip,map_mul,starRingEnd_self_apply,← mul_assoc,inv,one_mul]

theorem polygon_side_charts {N : ℕ} (h : 2≤N) {z : ℂ} (sm : ‖z‖<1)
    (nz : z≠0) (core : (regularMirrors (2*N) (by omega)).Core z) :
    ∃ F, UnramifiedAt F z ∧ ∀ᶠ w in 𝓝 z,
      ((regularMirrors (2*N) (by omega)).Core w → F w=polygonInverse N h w) ∧
      ∀ i, sidePower (regularCenter (2*N) i) w<0 →
        (regularMirrors (2*N) (by omega)).Core (sideReflection (regularCenter (2*N) i) w) →
        F w=sidePhase h i*conj (polygonInverse N h (sideReflection (regularCenter (2*N) i) w)) := by
  obtain ⟨F,reg,atCore⟩ := polygonInverse_chart_nonzero h nz sm core
  refine ⟨F,reg,atCore.and (eventually_all.mpr (fun i ↦ ?_))⟩
  let c := regularCenter (2*N) i
  have ok : 0≤sidePower c z := le_of_not_gt (core i)
  rcases eq_or_lt_of_le ok with edge|inside
  · have law := core_chart_side h sm nz core F reg.1 atCore i edge.symm
    have outside := regularCenter_outside (show 3≤2*N by omega) i
    have ne : z-c≠0 := sub_ne_zero.mpr (fun e ↦ (not_lt_of_ge outside.le) ((congrArg norm e).symm.trans_lt sm))
    have fixed := side_fixed ne edge.symm
    have cont := ((regularMirrors (2*N) (by omega)).continuous_reflect i).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr sm))
    have toz : Tendsto (sideReflection c) (𝓝 z) (𝓝 z) := by
      simpa only [fixed] using! (show ContinuousAt (sideReflection c) z from cont).tendsto
    filter_upwards [toz.eventually atCore,law] with w val eqn
    exact fun _ cw ↦ eqn.trans (congrArg (fun t : ℂ ↦ sidePhase h i*conj t) (val cw))
  · have co : Continuous (sidePower c) := by unfold sidePower; fun_prop
    exact (co.continuousAt.tendsto.eventually_const_lt inside).mono (fun _ pos neg ↦ (pos.not_gt neg).elim)

end OggCES.CDT.Schwarz

