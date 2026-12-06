module
public import OggCES.CDTPolygonCells
public import OggCES.CDTPolygonDiskMap

/-! Unramified analytic charts of the folded inverse at all nonzero points
of the polygon. Agreement on overlapping radial cells follows from the
identity principle along the common radius. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex Set Metric Filter Function
open scoped ComplexConjugate Topology

theorem unramified_angular {a : ℂ} (na : a≠0) (b : Bool) (f : ℂ → ℂ) {z : ℂ}
    (reg : UnramifiedAt f (angularBack a b z)) :
    UnramifiedAt (fun w ↦ angularMap a b (f (angularBack a b w))) z := by
  have hz : HasDerivAt (fun w : ℂ ↦ w/a) (1/a) z := (hasDerivAt_id z).div_const a
  have an : AnalyticAt ℂ (fun w : ℂ ↦ w/a) z := analyticAt_id.div_const
  have mapreg {g : ℂ → ℂ} (good : UnramifiedAt g (z/a)) :
      UnramifiedAt (fun w ↦ a*g (w/a)) z := by
    refine ⟨analyticAt_const.mul (good.1.comp (f:=fun w : ℂ ↦ w/a) an),?_⟩
    have d : HasDerivAt (fun w ↦ a*g (w/a)) (a*(deriv g (z/a)*(1/a))) z :=
      (good.1.differentiableAt.hasDerivAt.comp z hz).const_mul _
    rw [d.deriv]
    exact mul_ne_zero na (mul_ne_zero good.2 (div_ne_zero one_ne_zero na))
  cases b
  · exact mapreg reg
  · apply mapreg (g:=conj ∘ f ∘ conj)
    have cf := (show AnalyticAt ℂ f (conj (z/a)) from reg.1)
    refine ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_,?_⟩
    · filter_upwards [(continuous_conj.tendsto (z/a)).eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp cf)] with w hw
      exact differentiableAt_conj_conj_iff.mpr hw
    · have d : HasDerivAt (conj ∘ f ∘ conj) (conj (deriv f (conj (z/a)))) (z/a) := by
        simpa only [starRingEnd_self_apply] using cf.differentiableAt.hasDerivAt.conj_conj
      rw [d.deriv]
      exact (map_ne_zero _).mpr reg.2

theorem core_contract {N : ℕ} (h : 2≤N) {w : ℂ} (sm : ‖w‖<1)
    (core : (regularMirrors (2*N) (by omega)).Core w) {r : ℝ} (pr : 0<r) (sr : r<1) :
    (regularMirrors (2*N) (by omega)).Core ((r:ℂ)*w) := by
  intro i
  have ok : 0≤sidePower (regularCenter (2*N) i) w := le_of_not_gt (core i)
  have wn : normSq w<1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  change ¬ sidePower (regularCenter (2*N) i) ((r:ℂ)*w)<0
  apply not_lt_of_ge
  rw [sidePower_radial]
  exact add_nonneg (mul_nonneg pr.le ok) (mul_nonneg (sub_nonneg.mpr sr.le) (by nlinarith [mul_pos pr (sub_pos.mpr wn)]))

theorem cell_contract {N : ℕ} (i : SectorIndex N) {w : ℂ} (mem : w∈angularCell i)
    {r : ℝ} (pr : 0≤r) : (r:ℂ)*w ∈ angularCell i := by
  obtain ⟨s,hs,eqn⟩ := mem
  refine ⟨s,hs,?_⟩
  rw [norm_mul,Complex.norm_of_nonneg pr]
  calc
    _ = (r:ℂ)*angularMap (sectorPhase i) i.2 (radial ‖w‖ s) := congrArg (fun x : ℂ ↦ (r:ℂ)*x) eqn
    _ = _ := by cases i.2 <;> simp [angularMap,oriented,radial] <;> ring

private theorem local_cell_chart {N : ℕ} (h : 2≤N) (i : SectorIndex N) {z : ℂ} (nz : z≠0)
    (sm : ‖z‖<1) (core : (regularMirrors (2*N) (by omega)).Core z) (mem : z∈angularCell i) :
    ∃ F, UnramifiedAt F z ∧ ∀ᶠ w in 𝓝 z,
      (regularMirrors (2*N) (by omega)).Core w → w∈angularCell i → F w=polygonInverse N h w := by
  let a := sectorPhase i
  let b := i.2
  let v := angularBack a b z
  have na : a≠0 := Complex.exp_ne_zero _
  have vn : ‖v‖=‖z‖ := (norm_angularMap (a:=a) (norm_circlePoint _) b v).symm.trans
    (congrArg norm (angular_right na b z))
  obtain ⟨G,gh,gd,_,_,agree⟩ := closedInverse_analytic_chart h (vn ▸ sm) (cell_back_triangle h i sm core mem)
  refine ⟨_,unramified_angular na b G ⟨gh,gd⟩,?_⟩
  have near := (angularBack_continuous a b).continuousAt.tendsto.eventually (eventually_nhdsWithin_iff.mp agree)
  filter_upwards [near,eventually_ne_nhds nz,continuous_norm.continuousAt.tendsto.eventually_lt_const sm] with w good non small
  intro cw cellw
  rw [polygonInverse_cell h i non small cellw,good (cell_back_triangle h i small cw cellw)]

theorem overlap_germs {N : ℕ} (h : 2≤N) {i j : SectorIndex N} {z : ℂ} (nz : z≠0)
    (sm : ‖z‖<1) (core : (regularMirrors (2*N) (by omega)).Core z)
    (ci : z∈angularCell i) (cj : z∈angularCell j) {F G : ℂ → ℂ}
    (hf : AnalyticAt ℂ F z) (hg : AnalyticAt ℂ G z)
    (fi : ∀ᶠ w in 𝓝 z, (regularMirrors (2*N) (by omega)).Core w → w∈angularCell i → F w=polygonInverse N h w)
    (gj : ∀ᶠ w in 𝓝 z, (regularMirrors (2*N) (by omega)).Core w → w∈angularCell j → G w=polygonInverse N h w) :
    F =ᶠ[𝓝 z] G := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  let line := fun r : ℝ ↦ (r:ℂ)*z
  have lim' : Tendsto line (𝓝[<] 1) (𝓝 z) := by
    have con : Continuous line := Complex.continuous_ofReal.mul continuous_const
    simpa only [line,ofReal_one,one_mul] using (con.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have lim : Tendsto line (𝓝[<] 1) (𝓝[≠] z) := tendsto_nhdsWithin_iff.mpr ⟨lim',by
    filter_upwards [self_mem_nhdsWithin] with r sr
    intro e
    have eqn : (r:ℂ)*z=1*z := by simpa [line] using e
    have r1 : r=1 := by exact_mod_cast mul_right_cancel₀ nz eqn
    exact ne_of_lt (show r<1 from sr) r1⟩
  intro no
  have off := lim.eventually no
  have both := lim'.eventually (fi.and gj)
  have pos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0<r := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  obtain ⟨r,hn,vals,pr,sr⟩ := (off.and (both.and (pos.and self_mem_nhdsWithin))).exists
  have ray := core_contract h sm core pr (show r<1 from sr)
  exact hn ((vals.1 ray (cell_contract i ci pr.le)).trans (vals.2 ray (cell_contract j cj pr.le)).symm)

theorem polygonInverse_chart_nonzero {N : ℕ} (h : 2≤N) {z : ℂ} (nz : z≠0) (sm : ‖z‖<1)
    (core : (regularMirrors (2*N) (by omega)).Core z) :
    ∃ F, UnramifiedAt F z ∧ ∀ᶠ w in 𝓝 z, (regularMirrors (2*N) (by omega)).Core w → F w=polygonInverse N h w := by
  classical
  obtain ⟨i0,mem⟩ := exists_angularCell (show 0<N by omega) z
  obtain ⟨F,good,near⟩ := local_cell_chart h i0 nz sm core mem
  refine ⟨F,good,?_⟩
  suffices all : ∀ᶠ w in 𝓝 z, ∀ i : SectorIndex N, w∈angularCell i →
      (regularMirrors (2*N) (by omega)).Core w → F w=polygonInverse N h w from
    all.mono (fun w hw cw ↦ by obtain ⟨i,hi⟩ := exists_angularCell (show 0<N by omega) w; exact hw i hi cw)
  apply eventually_all.mpr
  intro j
  by_cases cj : z∈angularCell j
  · obtain ⟨G,gg,atj⟩ := local_cell_chart h j nz sm core cj
    filter_upwards [overlap_germs h nz sm core mem cj good.1 gg.1 near atj,atj] with w same localj
    exact fun hit cw ↦ same.trans (localj cw hit)
  · filter_upwards [(angularCell_closed j).isOpen_compl.mem_nhds cj] with w out
    exact fun hit ↦ (out hit).elim

end OggCES.CDT.Schwarz

