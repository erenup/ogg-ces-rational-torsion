module
public import OggCES.CDTSchwarzClosedTriangle
public import OggCES.CDTPolygonSymmetry
/-! Boundary values on the two radial sides of the normalized Schwarz triangle. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

def weakSector (N : ℕ) (z : ℂ) : Prop := z.im≤0 ∧ 0≤(z*sideRotation N).im
private theorem add_sector {N : ℕ} {z w : ℂ} (hz : weakSector N z) (hw : w∈fundamentalSector N) :
    z+w∈fundamentalSector N := by
  constructor
  · change (z+w).im<0
    rw [Complex.add_im];exact add_neg_of_nonpos_of_neg hz.1 hw.1
  · change 0<((z+w)*sideRotation N).im
    rw [add_mul,Complex.add_im]
    exact add_pos_of_nonneg_of_pos hz.2 hw.2

theorem radial_inward_value {N : ℕ} (h : 2≤N) {u w : ℂ} (safe : u∈starDomain N)
    (uw : weakSector N u) (ww : weakSector N w) (dw : ‖w‖<1) (power : 0<sidePower (firstCenter N h) w)
    (value : cutSchwarz N u=w) {d : ℝ} (dp : 0<d) (der : HasDerivAt (cutSchwarz N) (d:ℂ) u) :
    closedInverse N w=u := by
  let b := (-Complex.I)^((N:ℂ)⁻¹)
  have bs : b∈fundamentalSector N := root_in_sector h (by simp)
  let ray := fun r : ℝ ↦ (r:ℂ)*b
  have tend : Tendsto ray (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have cc : Continuous ray := Complex.continuous_ofReal.mul continuous_const
    simpa [ray] using (cc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  let g := fun r ↦ u+ray r
  let y := cutSchwarz N ∘ g
  have gl : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 u) := by simpa only [add_zero] using tend.const_add u
  have yl : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 w) := value ▸ (cutSchwarz_analytic h u safe).continuousAt.tendsto.comp gl
  let shift := fun z : ℂ ↦ cutSchwarz N (u+z)-w
  have ds : HasDerivAt shift (d:ℂ) 0 := by
    have shiftD : HasDerivAt (fun z : ℂ ↦ u+z) 1 0 := (hasDerivAt_id (0:ℂ)).const_add u
    have ct := (show HasDerivAt (cutSchwarz N) (d:ℂ) (u+0) by simpa using der).comp (0:ℂ) shiftD
    simpa [shift] using ct.sub_const w
  have tangent := sector_ray_tangent dp (by simp [shift,value]) ds bs
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  have src : ∀ᶠ r in 𝓝[>] (0:ℝ), g r∈fundamentalSector N := pos.mono fun _ rp ↦ add_sector uw (sector_rescale bs rp)
  have side : Continuous (sidePower (firstCenter N h)) := by unfold sidePower;fun_prop
  have tgt : ∀ᶠ r in 𝓝[>] (0:ℝ), y r∈openTriangle N := by
    filter_upwards [tangent,yl (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr dw)),(side.continuousAt.tendsto.comp yl).eventually_const_lt power] with r cone disk ok
    apply sector_in_triangle h _ (mem_ball_zero_iff.mp disk) ok
    have v := add_sector ww cone
    change w+(y r-w)∈fundamentalSector N at v
    simpa only [add_sub_cancel] using v
  have wt : Tendsto y (𝓝[>] (0:ℝ)) (𝓝[openTriangle N] w) := tendsto_nhdsWithin_iff.mpr ⟨yl,tgt⟩
  have mem : w∈closure (openTriangle N) := mem_closure_iff_nhdsWithin_neBot.mpr wt.neBot
  obtain ⟨F,fa,_,_,ag⟩ := closed_triangle_inverse_chart h dw mem
  have sal := closedInverse_chart_agrees fa ag
  have fv := sal.self_of_nhdsWithin mem
  refine fv.symm.trans (tendsto_nhds_unique (fa.continuousAt.tendsto.comp yl) ?_)
  apply gl.congr'
  filter_upwards [src,tgt,wt.eventually ag] with r rs rt eqn
  have m := triangle_surjective h rt
  exact (fundamental_univalence h (triangleInverse_spec h m).1 rs (triangleInverse_spec h m).2.1).symm.trans eqn.symm

private def rawReal (a x : ℝ) := ∫ t : ℝ, (1-t*x)⁻¹ ∂gaussMeasure a
private theorem cutGauss_real (a x : ℝ) : cutGauss a (x:ℂ)=(rawReal a x:ℂ) := by
  rw [cutGauss,rawReal,←integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun _ ↦ by push_cast;rfl)

private theorem axis_deriv {N : ℕ} (h : 2≤N) {u : ℂ} {x : ℝ} (pu : u^N=(x:ℂ)) (sx : x<1) :
    ∃ d : ℝ, 0<d ∧ HasDerivAt (cutSchwarz N) (d:ℂ) u := by
  have sl : (x:ℂ)∈slitDomain := Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr sx))
  have us : u∈starDomain N := by change u^N∈slitDomain;rwa [pu]
  have der := cutSchwarz_deriv h us
  have hp := pars h
  have nz : rawReal (lower N) x≠0 := by
    have ne := cutGauss_ne_zero hp.1 (by linarith [hp.2]) sl
    rw [cutGauss_real] at ne;exact_mod_cast ne
  refine ⟨(scale N)⁻¹/((1-x)*(rawReal (lower N) x)^2),
    div_pos (inv_pos.mpr (scale_pos h)) (mul_pos (sub_pos.mpr sx) (sq_pos_of_ne_zero nz)),?_⟩
  simpa only [pu,cutGauss_real,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow] using der

private theorem axis_real {N : ℕ} {ξ : ℂ} (nz : ξ≠0) {x t : ℝ} (power : (ξ*(t:ℂ))^N=(x:ℂ)) :
    cutSchwarz N (ξ*(t:ℂ))=ξ*((cutSchwarz N (ξ*(t:ℂ))/ξ).re:ℂ) := by
  let a : ℝ := (scale N)⁻¹*t*(rawReal (upper N) x/rawReal (lower N) x)
  have eqn : cutSchwarz N (ξ*(t:ℂ))=ξ*(a:ℂ) := by
    rw [cutSchwarz,power,cutGauss_real,cutGauss_real]
    dsimp [a];push_cast;ring
  rw [eqn,mul_div_cancel_left₀ _ nz,Complex.ofReal_re]

private theorem axis_surject {N : ℕ} (h : 2≤N) {ξ : ℂ} (nz : ξ≠0) {s : Set ℝ} (conn : IsPreconnected s)
    (zero : 0∈s) {l : Filter ℝ} [l.NeBot] (hs : l≤𝓟 s)
    (powers : ∀ t∈s, ∃ x : ℝ, x<1 ∧ (ξ*(t:ℂ))^N=(x:ℂ))
    (cusp : Tendsto (fun r : ℝ ↦ cutSchwarz N (ξ*(r:ℂ))) l (𝓝 ξ)) {r : ℝ} (rp : 0≤r) (sr : r<1) :
    ∃ t∈s, cutSchwarz N (ξ*(t:ℂ))=ξ*(r:ℂ) := by
  let f := fun t : ℝ ↦ (cutSchwarz N (ξ*(t:ℂ))/ξ).re
  have cc : ContinuousOn f s := by
    intro t ht
    obtain ⟨x,sx,px⟩ := powers t ht
    have m : ξ*(t:ℂ)∈starDomain N := by change _^N∈slitDomain;rw [px];apply Complex.mem_slitPlane_iff.mpr;left;simpa using sub_pos.mpr sx
    exact (Complex.continuous_re.continuousAt.comp (f:=fun t : ℝ ↦ cutSchwarz N (ξ*(t:ℂ))/ξ) (((cutSchwarz_analytic h _ m).continuousAt.comp (f:=fun t : ℝ ↦ ξ*(t:ℂ))
      (continuous_const.mul Complex.continuous_ofReal).continuousAt).div_const ξ)).continuousWithinAt
  have lf : Tendsto f l (𝓝 1) := by simpa only [f,Function.comp_def,div_self nz,Complex.one_re] using Complex.continuous_re.continuousAt.tendsto.comp (cusp.div_const ξ)
  have f0 : f 0=0 := by simp [f,cutSchwarz]
  obtain ⟨t,ht,eqn⟩ := conn.intermediate_value_Ico zero hs cc lf (show r∈Ico (f 0) 1 from ⟨by rwa [f0],sr⟩)
  obtain ⟨x,_,px⟩ := powers t ht
  refine ⟨t,ht,?_⟩
  rw [axis_real nz px,show (cutSchwarz N (ξ*(t:ℂ))/ξ).re=r from eqn]

theorem radial_weak {N : ℕ} (h : 2≤N) {r : ℝ} (hr : 0≤r) :
    weakSector N (r:ℂ) ∧ weakSector N (circlePoint (-polygonAngle N)*(r:ℂ)) := by
  let θ := polygonAngle N
  have np : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have ps : 0<θ := div_pos Real.pi_pos (zero_lt_one.trans np)
  have st : θ<Real.pi := div_lt_self Real.pi_pos np
  have si (a : ℝ) : (circlePoint a).im = Real.sin a := by
    rw [circlePoint,Complex.exp_mul_I];simp [Complex.sin_ofReal_re]
  have sp := Real.sin_pos_of_pos_of_lt_pi ps st
  have rot : sideRotation N=circlePoint θ := rfl
  have inv : circlePoint (-θ)*circlePoint θ=1 := by rw [←circlePoint_add,neg_add_cancel];simp [circlePoint]
  refine ⟨⟨by simp,?_⟩,⟨?_,?_⟩⟩
  · rw [rot];simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,si]
    exact mul_nonneg hr sp.le
  · change (circlePoint (-θ)*(r:ℂ)).im≤0
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,si,Real.sin_neg,neg_mul,neg_nonpos]
    exact mul_nonneg sp.le hr
  · change 0≤(circlePoint (-θ)*(r:ℂ)*sideRotation N).im
    rw [rot,show circlePoint (-θ)*(r:ℂ)*circlePoint θ=(circlePoint (-θ)*circlePoint θ)*(r:ℂ) by ring,inv,one_mul,Complex.ofReal_im]

theorem opposite_power {N : ℕ} (h : 2≤N) : (circlePoint (-polygonAngle N))^N=(-1:ℂ) := by
  rw [circlePoint,←Complex.exp_natCast_mul]
  have np : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (N:ℂ)*(((-polygonAngle N:ℝ):ℂ)*Complex.I) = -((Real.pi:ℂ)*Complex.I) by
    unfold polygonAngle;push_cast;field_simp,Complex.exp_neg,Complex.exp_pi_mul_I]
  simp

theorem closedInverse_positive_radius {N : ℕ} (h : 2≤N) {r : ℝ} (hr : 0<r) (sr : r<1) :
    ∃ t : ℝ, 0<t ∧ closedInverse N (r:ℂ)=(t:ℂ) := by
  let s := Ico (0:ℝ) 1
  have pows (t : ℝ) (ht : t∈s) : ∃ x : ℝ, x<1 ∧ ((1:ℂ)*(t:ℂ))^N=(x:ℂ) :=
    ⟨t^N,pow_lt_one₀ ht.1 ht.2 (by omega),by simp⟩
  have ev : ∀ᶠ t : ℝ in 𝓝[<] 1,t∈s :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have cusp : Tendsto (fun t : ℝ ↦ cutSchwarz N (1*(t:ℂ))) (𝓝[<] 1) (𝓝 (1:ℂ)) := by
    apply (schwarz_radial h).congr'
    filter_upwards [ev] with t ht
    rw [one_mul,cutSchwarz_eq h (mem_ball_zero_iff.mpr (by simpa [abs_of_nonneg ht.1] using ht.2))]
  obtain ⟨t,ht,vt⟩ := axis_surject h one_ne_zero isPreconnected_Ico (show 0∈s from ⟨le_rfl,zero_lt_one⟩)
    (tendsto_principal.mpr ev) pows cusp hr.le sr
  simp only [one_mul] at vt
  have pt : 0<t := lt_of_le_of_ne ht.1 (by intro e;subst t;simp [cutSchwarz] at vt;exact hr.ne' (by exact_mod_cast vt.symm))
  have x := pow_lt_one₀ ht.1 ht.2 (n:=N) (by omega)
  have eqn : (t:ℂ)^N=((t^N:ℝ):ℂ) := by simp
  have sl : (t:ℂ)∈starDomain N := by
    change _^N∈slitDomain;rw [eqn];exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [Complex.sub_re,Complex.one_re,Complex.ofReal_re] using sub_pos.mpr x))
  obtain ⟨d,pd,dd⟩ := axis_deriv h eqn x
  exact ⟨t,pt,radial_inward_value h sl (radial_weak h ht.1).1 (radial_weak h hr.le).1
    (by simpa [abs_of_pos hr] using sr) (radius_strict h hr.le sr ⟨0,by omega⟩) vt pd dd⟩

theorem closedInverse_opposite_radius {N : ℕ} (h : 2≤N) {r : ℝ} (hr : 0<r) (sr : r<1) :
    ∃ t : ℝ, 0<t ∧ closedInverse N (circlePoint (-polygonAngle N)*(r:ℂ))=circlePoint (-polygonAngle N)*(t:ℂ) := by
  let ξ := circlePoint (-polygonAngle N)
  have nz : ξ≠0 := Complex.exp_ne_zero _
  have pows (t : ℝ) (ht : 0≤t) : ∃ x : ℝ, x<1 ∧ (ξ*(t:ℂ))^N=(x:ℂ) := by
    refine ⟨-t^N,by linarith [pow_nonneg ht N],?_⟩
    rw [mul_pow,opposite_power h];push_cast;ring
  obtain ⟨t,ht,vt⟩ := axis_surject h nz isPreconnected_Ici (show 0∈Ici (0:ℝ) from le_rfl)
    (tendsto_principal.mpr (eventually_ge_atTop (0:ℝ))) pows (opposite_edge_limit h (opposite_power h)) hr.le sr
  have pt : 0<t := lt_of_le_of_ne ht (by intro e;subst t;simp [cutSchwarz,nz] at vt;exact hr.ne' vt)
  obtain ⟨x,sx,eqn⟩ := pows t ht
  have sl : ξ*(t:ℂ)∈starDomain N := by
    change _^N∈slitDomain;rw [eqn];exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr sx))
  obtain ⟨d,pd,dd⟩ := axis_deriv h eqn sx
  refine ⟨t,pt,radial_inward_value h sl (radial_weak h ht).2 (radial_weak h hr.le).2 ?_ (opposite_radius_strict h hr.le sr) vt pd dd⟩
  simpa [norm_mul,ξ,abs_of_pos hr] using sr

theorem closedInverse_radial_ratio {N : ℕ} (h : 2≤N) {r : ℝ} (hr : 0<r) (sr : r<1) :
    conj (closedInverse N (r:ℂ)/(r:ℂ))=closedInverse N (r:ℂ)/(r:ℂ) ∧
    let w := circlePoint (-polygonAngle N)*(r:ℂ)
    conj (closedInverse N w/w)=closedInverse N w/w := by
  obtain ⟨t,_,pt⟩ := closedInverse_positive_radius h hr sr
  obtain ⟨s,_,ps⟩ := closedInverse_opposite_radius h hr sr
  dsimp only
  have nz : circlePoint (-polygonAngle N)≠0 := Complex.exp_ne_zero _
  rw [pt,ps,mul_div_mul_left _ _ nz]
  simp

end OggCES.CDT.Schwarz
