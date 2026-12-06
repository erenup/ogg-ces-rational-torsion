module
public import OggCES.CDTSchwarzKlein
/-! Analytic inverse charts of the closed fundamental polygon, including its regular sides. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Set Filter Metric
open scoped Topology

/-- A subsequence of the genuine punctured-plane inverses has a finite
limit at every point of the closed triangle strictly inside the unit disk. -/
theorem inverse_source_subsequence {N : ℕ} (h : 2≤N) {w : ℂ} (hw : ‖w‖<1) {v : ℕ→ℂ}
    (tri : ∀ n, v n∈openTriangle N) (lim : Tendsto v atTop (𝓝 w)) :
    ∃ (u : ℂ) (φ : ℕ→ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ triangleInverse N (v (φ n))) atTop (𝓝 u) ∧ u^N≠1 := by
  let b := fun n ↦ triangleInverse N (v n)
  let x := fun n ↦ (b n)^N
  have hn : N≠0 := by omega
  have pv (n : ℕ) : x n=inverseBase N (v n) := Complex.cpow_nat_inv_pow _ hn
  have low (n : ℕ) : (x n).im<0 := pv n ▸ (inverseBase_spec (triangle_surjective h (tri n))).1
  have eqn (n : ℕ) : baseSchwarz N (x n)=v n := (pv n).trans (by rfl) ▸ (inverseBase_spec (triangle_surjective h (tri n))).2
  have bound : ∃ R : ℝ, ∃ᶠ n in atTop,b n∈closedBall 0 R := by
    by_contra! nb
    have far : Tendsto (fun n ↦ ‖b n‖) atTop atTop := by
      apply Filter.tendsto_atTop.mpr
      intro R
      filter_upwards [nb R] with n hn
      exact le_of_lt (lt_of_not_ge fun hh ↦ hn (mem_closedBall_zero_iff.mpr hh))
    have large : Tendsto (fun n ↦ ‖x n‖) atTop atTop := by
      simpa only [x,norm_pow,Function.comp_def] using (tendsto_pow_atTop (α:=ℝ) hn).comp far
    have cusp := baseSchwarz_at_infty h (.of_forall low) (tendsto_norm_atTop_iff_cobounded.mp large)
    have same := tendsto_nhds_unique (cusp.congr eqn) lim
    exact hw.ne ((congrArg norm same).symm.trans (norm_infty_vertex N))
  obtain ⟨R,fr⟩ := bound
  obtain ⟨u,_,φ,mono,cv⟩ := (isCompact_closedBall (0:ℂ) R).tendsto_subseq' fr
  refine ⟨u,φ,mono,cv,?_⟩
  intro e
  have xp : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 (1:ℂ)) := e ▸ cv.pow N
  have ev := baseSchwarz_at_one h |>.comp (tendsto_nhdsWithin_iff.mpr ⟨xp,.of_forall fun n ↦ low (φ n)⟩)
  have same := tendsto_nhds_unique (ev.congr' (.of_forall fun n ↦ eqn (φ n))) (lim.comp mono.tendsto_atTop)
  exact hw.ne (by rw [←same,norm_one])

private theorem local_chart {f : ℂ→ℂ} {z : ℂ} (an : AnalyticAt ℂ f z) (nz : deriv f z ≠ 0) :
    ∃ F : ℂ→ℂ, AnalyticAt ℂ F (f z) ∧ F (f z)=z ∧ deriv F (f z)≠0 ∧
      (∀ᶠ t in 𝓝 z, F (f t)=t) := by
  let F := an.hasStrictDerivAt.localInverse f _ z nz
  have left := an.hasStrictDerivAt.eventually_left_inverse nz
  refine ⟨F,an.analyticAt_localInverse nz,left.self_of_nhds,?_,left⟩
  exact (an.hasStrictDerivAt.to_localInverse nz).hasDerivAt.deriv ▸ inv_ne_zero nz

private theorem chart_eq_near_sample {N : ℕ} (h : 2≤N) {u : ℂ} {F : ℂ→ℂ}
    (left : ∀ᶠ t in 𝓝 u, F (cutSchwarz N t)=t) {v : ℕ→ℂ}
    (tri : ∀ n, v n∈openTriangle N) (cv : Tendsto (triangleInverse N ∘ v) atTop (𝓝 u)) :
    ∀ᶠ n in atTop, F=ᶠ[𝓝 (v n)] triangleInverse N := by
  obtain ⟨U,sub,op,mem⟩ := _root_.mem_nhds_iff.mp left
  have ev := cv (op.mem_nhds mem)
  filter_upwards [ev] with n hn
  have m : v n∈lowerImage N := triangle_surjective h (tri n)
  have cont := (triangleInverse_analytic h (v n) m).continuousAt
  filter_upwards [cont.preimage_mem_nhds (op.mem_nhds hn),(isOpen_lowerImage h).mem_nhds m] with t near inside
  have eqn : F (cutSchwarz N (triangleInverse N t))=triangleInverse N t := sub near
  rwa [(triangleInverse_spec h inside).2.1] at eqn

/-- The continuation from the cut plane furnishes the inverse chart at
each regular source point, including both radial edges and their intersection. -/
private theorem regular_source_chart {N : ℕ} (h : 2≤N) {w u : ℂ} (hw : ‖w‖<1)
    (hu : u∈starDomain N) {v : ℕ→ℂ} (tri : ∀ n, v n∈openTriangle N)
    (lim : Tendsto v atTop (𝓝 w)) (cv : Tendsto (triangleInverse N ∘ v) atTop (𝓝 u)) :
    ∃ F : ℂ→ℂ, AnalyticAt ℂ F w ∧ F w=u ∧ deriv F w≠0 ∧
      F=ᶠ[𝓝[openTriangle N] w] triangleInverse N := by
  have an := cutSchwarz_analytic h u hu
  have eqn : cutSchwarz N u=w := tendsto_nhds_unique
    ((an.continuousAt.tendsto.comp cv).congr' (.of_forall fun n ↦ (triangleInverse_spec h (triangle_surjective h (tri n))).2.1)) lim
  have pos := pars h
  have nz : deriv (cutSchwarz N) u≠0 := by
    rw [(cutSchwarz_deriv h hu).deriv]
    exact div_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos h).ne'))
      (mul_ne_zero (Complex.slitPlane_ne_zero hu) (pow_ne_zero _ (cutGauss_ne_zero pos.1 (by linarith [pos.2]) hu)))
  obtain ⟨F,ef,val,der,left⟩ := local_chart an nz
  rw [eqn] at ef val der
  refine ⟨F,ef,val,der,boundary_germ_agreement h hw ef ?_⟩
  apply lim.frequently
  exact ((chart_eq_near_sample h left tri cv).and (.of_forall tri)).mono (fun _ ⟨same,inside⟩ ↦ ⟨inside,same⟩) |>.frequently


private theorem bank_source_chart {N : ℕ} (h : 2≤N) {w : ℂ} (hw : ‖w‖<1) {x : ℝ} (hx : 1<x)
    {v : ℕ→ℂ} (tri : ∀ n, v n∈openTriangle N) (lim : Tendsto v atTop (𝓝 w))
    (cv : Tendsto (inverseBase N ∘ v) atTop (𝓝 (x:ℂ))) :
    ∃ F : ℂ→ℂ, AnalyticAt ℂ F w ∧ F w=(x:ℂ)^((N:ℂ)⁻¹) ∧ deriv F w≠0 ∧
      F=ᶠ[𝓝[openTriangle N] w] triangleInverse N := by
  have an := bankChart_analytic h hx
  have nz := bankChart_deriv_ne_zero h hx
  have eqn : bankChart N (x:ℂ)=w := by
    apply tendsto_nhds_unique _ lim
    apply (an.continuousAt.tendsto.comp cv).congr'
    apply Eventually.of_forall
    intro n
    have s := inverseBase_spec (triangle_surjective h (tri n))
    exact (baseSchwarz_eq_bankChart h s.1).symm.trans s.2
  obtain ⟨G,ga,gv,gd,left⟩ := local_chart an nz
  rw [eqn] at ga gv gd
  let k : ℂ := (N:ℂ)⁻¹
  let F := fun t ↦ (G t)^k
  have safe : G w∈Complex.slitPlane := gv ▸ Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans hx))
  have fa : AnalyticAt ℂ F w := ga.cpow analyticAt_const safe
  refine ⟨F,fa,congrArg (fun t : ℂ ↦ t^k) gv,?_,boundary_germ_agreement h hw fa ?_⟩
  · have d := (Complex.hasStrictDerivAt_cpow_const (c:=k) safe).hasDerivAt.comp w ga.differentiableAt.hasDerivAt
    rw [show deriv F w=_ from d.deriv]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero safe)))) gd
  · obtain ⟨U,sub,op,mem⟩ := _root_.mem_nhds_iff.mp left
    apply lim.frequently
    apply Eventually.frequently
    filter_upwards [cv (op.mem_nhds mem)] with n hn
    refine ⟨tri n,?_⟩
    have m := triangle_surjective h (tri n)
    have cont := (inverseBase_analytic h (v n) m).continuousAt
    filter_upwards [cont.preimage_mem_nhds (op.mem_nhds hn),(isOpen_lowerImage h).mem_nhds m] with t near inside
    have v := inverseBase_spec inside
    have e := sub near
    change G (bankChart N (inverseBase N t)) = inverseBase N t at e
    rw [←baseSchwarz_eq_bankChart h v.1,v.2] at e
    exact congrArg (fun z : ℂ ↦ z^k) e

/-- Each finite point of the closed fundamental triangle has a holomorphic
inverse chart, including geodesic edges. The chart is locally univalent
and its value avoids every removed root of unity. -/
theorem closed_triangle_inverse_chart {N : ℕ} (h : 2≤N) {w : ℂ} (hw : ‖w‖<1)
    (mem : w∈closure (openTriangle N)) :
    ∃ F : ℂ→ℂ, AnalyticAt ℂ F w ∧ deriv F w≠0 ∧ (F w)^N≠1 ∧
      F=ᶠ[𝓝[openTriangle N] w] triangleInverse N := by
  obtain ⟨v,tri,lim⟩ := mem_closure_iff_seq_limit.mp mem
  obtain ⟨u,φ,inc,cv,n1⟩ := inverse_source_subsequence h hw tri lim
  let y := v ∘ φ
  have yt (n : ℕ) : y n∈openTriangle N := tri (φ n)
  have yl : Tendsto y atTop (𝓝 w) := lim.comp inc.tendsto_atTop
  have uc : Tendsto (triangleInverse N ∘ y) atTop (𝓝 u) := cv
  have hn : N≠0 := by omega
  by_cases su : u∈starDomain N
  · obtain ⟨F,fa,fv,fd,matchg⟩ := regular_source_chart h hw su yt yl uc
    exact ⟨F,fa,fd,fv ▸ n1,matchg⟩
  · let x := u^N
    have cut : ¬ ((1-x).re>0 ∨ (1-x).im≠0) := fun ok ↦ su (Complex.mem_slitPlane_iff.mpr ok)
    push Not at cut
    have realx : (x.re:ℂ)=x := Complex.ext rfl (by have hh := cut.2;symm;simpa using hh)
    have gt : 1<x.re := by
      have ge : 1≤x.re := by have hh := cut.1;simp only [Complex.sub_re,Complex.one_re] at hh;linarith
      exact lt_of_le_of_ne ge (fun e ↦ n1 (by rw [show u^N=x from rfl,←realx,←e,Complex.ofReal_one]))
    have xc : Tendsto (inverseBase N ∘ y) atTop (𝓝 (x.re:ℂ)) := by
      rw [realx]
      simpa only [triangleInverse,Complex.cpow_nat_inv_pow _ hn,Function.comp_def] using uc.pow N
    obtain ⟨F,fa,fv,fd,matchg⟩ := bank_source_chart h hw gt yt yl xc
    refine ⟨F,fa,fd,?_,matchg⟩
    rw [fv,Complex.cpow_nat_inv_pow _ hn,realx]
    exact n1


/-- Value of the unique continuation to the closed triangle. -/
def closedInverse (N : ℕ) (w : ℂ) : ℂ := limUnder (𝓝[openTriangle N] w) (triangleInverse N)

theorem closedInverse_chart_agrees {N : ℕ} {w : ℂ} {F : ℂ→ℂ} (an : AnalyticAt ℂ F w)
    (agree : F=ᶠ[𝓝[openTriangle N] w] triangleInverse N) :
    F=ᶠ[𝓝[closure (openTriangle N)] w] closedInverse N := by
  obtain ⟨U,hu,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp agree
  obtain ⟨A,inc,op,wa⟩ := _root_.mem_nhds_iff.mp hu
  have eqn (t : ℂ) (ht : t∈A∩openTriangle N) : F t=triangleInverse N t := sub ⟨inc ht.1,ht.2⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds wa),mem_nhdsWithin_of_mem_nhds an.eventually_analyticAt,self_mem_nhdsWithin] with z za az mem
  have _ : (𝓝[openTriangle N] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp mem
  have same : F=ᶠ[𝓝[openTriangle N] z] triangleInverse N := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds za),self_mem_nhdsWithin] with t ta tr
    exact eqn t ⟨ta,tr⟩
  exact (az.continuousAt.continuousWithinAt.tendsto.congr' same).limUnder_eq.symm

theorem closedInverse_analytic_chart {N : ℕ} (h : 2≤N) {w : ℂ} (hw : ‖w‖<1) (mem : w∈closure (openTriangle N)) :
    ∃ F : ℂ→ℂ, AnalyticAt ℂ F w ∧ deriv F w≠0 ∧ (F w)^N≠1 ∧ F w=closedInverse N w ∧
      F=ᶠ[𝓝[closure (openTriangle N)] w] closedInverse N := by
  obtain ⟨F,ha,der,non,agree⟩ := closed_triangle_inverse_chart h hw mem
  have eqn := closedInverse_chart_agrees ha agree
  exact ⟨F,ha,der,non,eqn.self_of_nhdsWithin mem,eqn⟩


theorem sector_ray_tangent {N : ℕ} {F : ℂ→ℂ} {c : ℝ} (pos : 0<c) (val : F 0=0)
    (df : HasDerivAt F (c:ℂ) 0) {w : ℂ} (hw : w∈fundamentalSector N) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, F ((r:ℂ)*w)∈fundamentalSector N := by
  have nz : w≠0 := fun eq ↦ by have := hw.1;simp [eq] at this
  let g := fun r : ℝ ↦ (r:ℂ)*w
  have tend : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have co : Continuous g := Complex.continuous_ofReal.mul continuous_const
    simpa [g] using (co.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have p : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  have punct : Tendsto g (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨tend,
    p.mono fun r hr ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') nz⟩
  have slope := df.tendsto_slope_zero.comp punct
  have lim : Tendsto (fun r : ℝ ↦ w*((g r)⁻¹*F (g r))) (𝓝[>] 0) (𝓝 (w*(c:ℂ))) := by
    simpa only [Function.comp_apply,val,zero_add,sub_zero,smul_eq_mul] using slope.const_mul w
  have start : w*(c:ℂ)∈fundamentalSector N := mul_comm w _ ▸ sector_rescale hw pos
  filter_upwards [p,lim ((sector_isOpen N).mem_nhds start)] with r hr hm
  have sec := sector_rescale hm hr
  change (r:ℂ)*(w*((g r)⁻¹*F (g r)))∈fundamentalSector N at sec
  rwa [show (r:ℂ)*(w*((g r)⁻¹*F (g r)))=F (g r) by
    change (r:ℂ)*(w*(((r:ℂ)*w)⁻¹*F (g r)))=_
    rw [←mul_assoc,←mul_assoc,mul_inv_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') nz),one_mul]] at sec

/-- At the finite vertex the genuine analytic inverse is normalized to
the hypergeometric Gamma quotient. The equality holds on the closed triangle germ. -/
theorem closedInverse_origin_inverse {N : ℕ} (h : 2≤N) :
    ∃ F : ℂ→ℂ, AnalyticAt ℂ F 0 ∧ F 0=0 ∧ HasStrictDerivAt F (scale N:ℂ) 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), F (cutSchwarz N t)=t) ∧ (∀ᶠ t in 𝓝 (0:ℂ), cutSchwarz N (F t)=t) ∧
      F=ᶠ[𝓝[closure (openTriangle N)] 0] closedInverse N := by
  have zs : (0:ℂ)∈starDomain N := by change 1-(0:ℂ)^N∈Complex.slitPlane;simp [show N≠0 by omega]
  have an := cutSchwarz_analytic h 0 zs
  have val : cutSchwarz N 0=0 := by simp [cutSchwarz]
  have ne : (scale N:ℂ)⁻¹≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos h).ne')
  have dd : deriv (cutSchwarz N) 0=(scale N:ℂ)⁻¹ := by
    have eqn : cutSchwarz N=ᶠ[𝓝 (0:ℂ)] schwarz N :=
      Filter.mem_of_superset (ball_mem_nhds (0:ℂ) one_pos) fun _ mem ↦ cutSchwarz_eq h mem
    rw [eqn.deriv_eq,(schwarz_deriv_zero h).hasDerivAt.deriv]
  have dn := dd ▸ ne
  let F := an.hasStrictDerivAt.localInverse _ _ _ dn
  have fa : AnalyticAt ℂ F 0 := val ▸ an.analyticAt_localInverse dn
  have left : ∀ᶠ t in 𝓝 (0:ℂ), F (cutSchwarz N t)=t := an.hasStrictDerivAt.eventually_left_inverse dn
  have fv : F 0=0 := by simpa only [val] using left.self_of_nhds
  have fd : HasStrictDerivAt F (scale N:ℂ) 0 := by
    simpa only [dd,inv_inv,val] using an.hasStrictDerivAt.to_localInverse dn
  have right : ∀ᶠ t in 𝓝 (0:ℂ), cutSchwarz N (F t)=t := by simpa only [val] using an.hasStrictDerivAt.eventually_right_inverse dn
  refine ⟨F,fa,fv,fd,left,right,closedInverse_chart_agrees fa (boundary_germ_agreement h (by simp) fa ?_)⟩
  let w := (-Complex.I)^((N:ℂ)⁻¹)
  have ww : w∈fundamentalSector N := root_in_sector h (by simp)
  let g := fun r : ℝ ↦ (r:ℂ)*w
  have co : Continuous g := Complex.continuous_ofReal.mul continuous_const
  have gt : Tendsto g (𝓝[>] 0) (𝓝 0) := by simpa [g] using (co.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have c := an.continuousAt.tendsto.comp gt
  rw [val] at c
  have hgt : Tendsto (cutSchwarz N ∘ g) (𝓝[>] 0) (𝓝 0) := c
  let wall := {z : ℂ | sideHeight N * Complex.normSq (1-z)<2*z.im}
  have op : IsOpen wall := isOpen_lt (continuous_const.mul (Complex.continuous_normSq.comp (continuous_const.sub continuous_id))) (continuous_const.mul Complex.continuous_im)
  have wall0 : 0∈wall := by simpa [wall] using sideHeight_neg h
  obtain ⟨A,sub,oa,am⟩ := _root_.mem_nhds_iff.mp left
  apply hgt.frequently
  apply Eventually.frequently
  have sp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  have st := sector_ray_tangent (inv_pos.mpr (scale_pos h)) val
    (by simpa only [Complex.ofReal_inv] using (dd ▸ an.differentiableAt.hasDerivAt)) ww
  filter_upwards [sp,st,hgt (ball_mem_nhds 0 one_pos),hgt (op.mem_nhds wall0),gt (oa.mem_nhds am)] with r rp cone disk side src
  let y := cutSchwarz N (g r)
  have ss : g r∈fundamentalSector N := sector_rescale ww rp
  have tri : y∈openTriangle N := ⟨cone,mem_ball_zero_iff.mp disk,(cayley_height_iff (mem_ball_zero_iff.mp disk)).mpr side⟩
  have m : y∈lowerImage N := triangle_surjective h tri
  have eqn : triangleInverse N y=g r := fundamental_univalence h (triangleInverse_spec h m).1 ss (triangleInverse_spec h m).2.1
  refine ⟨tri,?_⟩
  have cont := (triangleInverse_analytic h y m).continuousAt
  filter_upwards [cont.preimage_mem_nhds (oa.mem_nhds (eqn ▸ src)),(isOpen_lowerImage h).mem_nhds m] with t near inside
  have e : F (cutSchwarz N (triangleInverse N t))=triangleInverse N t := sub near
  rwa [(triangleInverse_spec h inside).2.1] at e


theorem closedInverse_origin {N : ℕ} (h : 2≤N) :
    ∃ F : ℂ→ℂ, AnalyticAt ℂ F 0 ∧ F 0=0 ∧ HasStrictDerivAt F (scale N:ℂ) 0 ∧
      F=ᶠ[𝓝[closure (openTriangle N)] 0] closedInverse N := by
  obtain ⟨F,ha,val,der,_,_,ag⟩ := closedInverse_origin_inverse h
  exact ⟨F,ha,val,der,ag⟩

open scoped ComplexConjugate

theorem cutSchwarz_rotate {N : ℕ} {a : ℂ} (pow : a^N=1) (z : ℂ) :
    cutSchwarz N (a*z)=a*cutSchwarz N z := by
  simp only [cutSchwarz,mul_pow,pow,one_mul];ring

/-- The same gamma-normalized chart works in every dihedral sector
at the finite vertex, on a full neighborhood of zero. -/
theorem closedInverse_origin_equivariant {N : ℕ} (h : 2≤N) :
    ∃ F : ℂ→ℂ, AnalyticAt ℂ F 0 ∧ F 0=0 ∧ HasStrictDerivAt F (scale N:ℂ) 0 ∧
      (F=ᶠ[𝓝[closure (openTriangle N)] 0] closedInverse N) ∧
      ∀ (a : ℂ), a^N=1 → ∀ b : Bool, ∀ᶠ z in 𝓝 (0:ℂ),
        F (a*(if b then conj z else z))=a*(if b then conj (F z) else F z) := by
  obtain ⟨F,ha,val,der,left,right,ag⟩ := closedInverse_origin_inverse h
  refine ⟨F,ha,val,der,ag,?_⟩
  intro a pa b
  let ψ := fun z : ℂ ↦ a*(if b then conj z else z)
  have co : Continuous ψ := by cases b <;> simp only [ψ,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have zero : ψ 0=0 := by cases b <;> simp [ψ]
  have equiv (z : ℂ) : cutSchwarz N (ψ z)=ψ (cutSchwarz N z) := by
    cases b
    · exact cutSchwarz_rotate pa z
    · simp only [ψ,ite_true,cutSchwarz_rotate pa,cutSchwarz_conj]
  have small : Tendsto (ψ ∘ F) (𝓝 0) (𝓝 0) := by simpa only [val,zero] using co.continuousAt.tendsto.comp (ha.continuousAt.tendsto)
  filter_upwards [small.eventually left,right] with z l r
  change F (cutSchwarz N (ψ (F z)))=ψ (F z) at l
  rwa [equiv,r] at l

end OggCES.CDT.Schwarz
