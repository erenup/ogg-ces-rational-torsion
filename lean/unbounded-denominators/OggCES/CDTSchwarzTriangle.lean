module
public import OggCES.CDTSchwarzIdealVertices

/-! Boundary values of the fundamental Schwarz triangle in the base variable. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

def sideRotation (N : ℕ) : ℂ := Complex.exp ((Real.pi/(N:ℝ):ℝ)*Complex.I)
def sideHeight (N : ℕ) : ℝ := (bankPhase (lower N)).im/(bankPhase (lower N)).re

def openTriangle (N : ℕ) : Set ℂ :=
  {w | w∈fundamentalSector N ∧ ‖w‖<1 ∧ sideHeight N < ((1+w)/(1-w)).im}

def prefactor (N : ℕ) (x : ℂ) : ℂ :=
  (scale N:ℂ)⁻¹*(cutGauss (upper N) x/cutGauss (lower N) x)

theorem base_formula {N : ℕ} (h : 2≤N) (x : ℂ) :
    baseSchwarz N x = x^((N:ℂ)⁻¹)*prefactor N x := by
  rw [baseSchwarz,cutSchwarz,Complex.cpow_nat_inv_pow _ (by omega)]
  unfold prefactor;ring

private theorem pref_cont {N : ℕ} (h : 2≤N) {x : ℂ} (hx : x∈slitDomain) :
    ContinuousAt (prefactor N) x := by
  have hp := pars h
  have u : upper N=1-lower N := by unfold upper lower;ring
  have up : 0<upper N := by rw [u];linarith [hp.2]
  have us : upper N<1 := by rw [u];linarith [hp.1]
  have ls : lower N<1 := by linarith [hp.2]
  exact continuousAt_const.mul (((cutGauss_analytic up us x hx).continuousAt).div
    ((cutGauss_analytic hp.1 ls x hx).continuousAt) (cutGauss_ne_zero hp.1 ls hx))

private theorem pref_real (N : ℕ) (x : ℝ) : (prefactor N (x:ℂ)).im=0 := by
  have ga (a : ℝ) : cutGauss a (x:ℂ)=((∫ t : ℝ, (1-t*x)⁻¹ ∂gaussMeasure a:ℝ):ℂ) := by
    rw [cutGauss,← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun t ↦ by push_cast;rfl)
  simp only [prefactor,ga,←Complex.ofReal_inv,←Complex.ofReal_div,←Complex.ofReal_mul,Complex.ofReal_im]

private theorem slit_real {x : ℝ} (hx : x<1) : (x:ℂ)∈slitDomain :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr hx))

/-- Away from the two ideal vertices, every boundary cluster value lands
on one of the three explicit geodesic sides (or at the finite vertex). -/
theorem baseSchwarz_real_boundary {N : ℕ} (h : 2≤N) (x : ℝ) :
    ∃ w : ℂ, w∉openTriangle N ∧
      Tendsto (baseSchwarz N) (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) (𝓝 w) := by
  let l := 𝓝[{z : ℂ | z.im<0}] (x:ℂ)
  let k : ℂ := (N:ℂ)⁻¹
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have kr : (((N:ℝ)⁻¹ : ℝ):ℂ)=k := by simp [k]
  have pos : 0<k.re := by rw [←kr];exact inv_pos.mpr np
  have idlim : Tendsto id l (𝓝 (x:ℂ)) := nhdsWithin_le_nhds
  rcases lt_trichotomy x 1 with sx|rfl|sx
  · have F := (pref_cont h (slit_real sx)).tendsto.mono_left (show l≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)
    have fi := pref_real N x
    by_cases hx : 0≤x
    · have ct := Complex.continuousAt_cpow_const_of_re_pos (z:=(x:ℂ)) (Or.inl hx) pos
      have realpow : ((x:ℂ)^k).im=0 := by rw [←kr,←Complex.ofReal_cpow hx,Complex.ofReal_im]
      refine ⟨(x:ℂ)^k*prefactor N (x:ℂ),fun mem ↦ ?_,?_⟩
      · have low := mem.1.1
        simp only [Set.mem_ofPred_eq,Complex.mul_im,fi,realpow,mul_zero,zero_mul,add_zero,lt_self_iff_false] at low
      · apply ((ct.tendsto.mono_left nhdsWithin_le_nhds).mul F).congr'
        exact .of_forall fun z ↦ (base_formula h z).symm
    · have neg := lt_of_not_ge hx
      let b : ℂ := ((Real.log ‖(x:ℂ)‖:ℝ):ℂ)-Real.pi*Complex.I
      have lg : Tendsto Complex.log l (𝓝 b) := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero neg rfl
      have cv := (Complex.continuous_exp.tendsto (b*k)).comp (lg.mul_const k)
      have cp : Tendsto (fun z : ℂ ↦ z^k) l (𝓝 (Complex.exp (b*k))) := by
        apply cv.congr'
        filter_upwards [show ∀ᶠ z in l, z.im<0 from self_mem_nhdsWithin] with z hz
        have nz : z≠0 := by intro e;simp [e] at hz
        exact (Complex.cpow_def_of_ne_zero nz _).symm
      have realpart : (Complex.exp (b*k)*sideRotation N).im=0 := by
        rw [sideRotation,←Complex.exp_add,show b*k+↑(Real.pi/(N:ℝ))*Complex.I=↑(Real.log ‖(x:ℂ)‖*(N:ℝ)⁻¹) by
          dsimp only [b,k];push_cast;ring,←Complex.ofReal_exp,Complex.ofReal_im]
      refine ⟨Complex.exp (b*k)*prefactor N (x:ℂ),fun mem ↦ ?_,?_⟩
      · have rot := mem.1.2
        change 0<((Complex.exp (b*k)*prefactor N (x:ℂ))*sideRotation N).im at rot
        rw [show Complex.exp (b*k)*prefactor N (x:ℂ)*sideRotation N
          = (Complex.exp (b*k)*sideRotation N)*prefactor N (x:ℂ) by ring,
          Complex.mul_im,realpart,fi,mul_zero,zero_mul,add_zero] at rot
        exact (lt_irrefl 0) rot
      · apply (cp.mul F).congr'
        exact .of_forall fun z ↦ (base_formula h z).symm
  · refine ⟨1,fun mem ↦ ?_,by simpa using baseSchwarz_at_one h⟩
    simpa only [norm_one,lt_self_iff_false] using mem.2.1
  · let w := thirdEdge N x⁻¹
    have across := baseSchwarz_across_bank h sx
    have bd := thirdEdge_cayley h (inv_pos.mpr (zero_lt_one.trans sx)) (inv_lt_one_of_one_lt₀ sx)
    have height : ((1+w)/(1-w)).im=sideHeight N := by
      change ((1+thirdEdge N x⁻¹)/(1-thirdEdge N x⁻¹)).im=_
      rw [bd];simp [sideHeight,←Complex.ofReal_div]
    refine ⟨w,fun mem ↦ (lt_irrefl _ <| height ▸ mem.2.2),?_⟩
    change Tendsto _ _ (𝓝 (thirdEdge N x⁻¹))
    rw [←bankChart_real sx]
    exact (across.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' across.2.symm


def lowerImage (N : ℕ) : Set ℂ := (baseSchwarz N) '' {z : ℂ | z.im<0}

/-- A sequence of inverse images of a point in the open triangle cannot
escape through a finite edge or an ideal vertex. -/
theorem triangle_inverse_compactness {N : ℕ} (h : 2≤N) {x : ℕ→ℂ}
    (hx : ∀ n, (x n).im<0) {w : ℂ} (hw : w∈openTriangle N)
    (limit : Tendsto (baseSchwarz N ∘ x) atTop (𝓝 w)) :
    ∃ z : ℂ, z.im<0 ∧ baseSchwarz N z=w ∧
      ∃ φ : ℕ→ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z) := by
  by_cases hb : ∃ R : ℝ, ∃ᶠ n in atTop, x n∈closedBall 0 R
  · obtain ⟨R,freq⟩ := hb
    obtain ⟨z,_,φ,mono,cv⟩ := (isCompact_closedBall (0:ℂ) R).tendsto_subseq' freq
    have low : ∀ᶠ n in atTop, ((x ∘ φ) n).im<0 := .of_forall fun n ↦ hx (φ n)
    have zle : z.im≤0 := le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp cv) (low.mono fun _ k ↦ k.le)
    have next := limit.comp mono.tendsto_atTop
    have within : Tendsto (x ∘ φ) atTop (𝓝[{z : ℂ|z.im<0}] z) := tendsto_nhdsWithin_iff.mpr ⟨cv,low⟩
    rcases lt_or_eq_of_le zle with zn|zr
    · have op : IsOpen {z : ℂ|z.im<0} := isOpen_lt Complex.continuous_im continuous_const
      have cc := (bankChart_analytic_lower h z zn).continuousAt
      have cf := cc.congr_of_eventuallyEq (Filter.mem_of_superset (op.mem_nhds zn) fun _ hm ↦ baseSchwarz_eq_bankChart h hm)
      exact ⟨z,zn,tendsto_nhds_unique (cf.tendsto.comp cv) next,φ,mono,cv⟩
    · have eqn : (z.re:ℂ)=z := Complex.ext rfl (by simpa using zr.symm)
      obtain ⟨v,out,edge⟩ := baseSchwarz_real_boundary h z.re
      rw [eqn] at edge
      exact (out ((tendsto_nhds_unique (edge.comp within) next).symm ▸ hw)).elim
  · have far : Tendsto (fun n ↦ ‖x n‖) atTop atTop := by
      apply Filter.tendsto_atTop.mpr
      intro R
      have hh : ¬ ∃ᶠ n in atTop, x n∈closedBall 0 R := fun he ↦ hb ⟨R,he⟩
      filter_upwards [not_frequently.mp hh] with n hn
      exact le_of_lt (lt_of_not_ge (fun e : R≥‖x n‖ ↦ hn (mem_closedBall_zero_iff.mpr e)))
    have edge := baseSchwarz_at_infty h (.of_forall hx) (tendsto_norm_atTop_iff_cobounded.mp far)
    have z := tendsto_nhds_unique edge limit
    have eqn := (congrArg norm z).symm.trans (norm_infty_vertex N)
    exact ((ne_of_lt hw.2.1) eqn).elim

theorem triangle_in_image_of_mem_closure {N : ℕ} (h : 2≤N) {w : ℂ} (hw : w∈openTriangle N)
    (mem : w∈closure (lowerImage N)) : w∈lowerImage N := by
  obtain ⟨v,hv,cv⟩ := mem_closure_iff_seq_limit.mp mem
  choose x hx he using hv
  obtain ⟨z,neg,value,_⟩ := triangle_inverse_compactness h hx hw (by simpa only [Function.comp_def,he] using cv)
  exact ⟨z,neg,value⟩


theorem baseSchwarz_local_inverse {N : ℕ} (h : 2≤N) {z : ℂ} (hz : z.im<0) :
    ∃ d : ℂ, d≠0 ∧ HasStrictDerivAt (baseSchwarz N) d z := by
  have hn : N≠0 := by omega
  have sl : z∈slitDomain := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hz.ne]))
  have sz : z∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne)
  let w := z^((N:ℂ)⁻¹)
  have pw : w^N=z := Complex.cpow_nat_inv_pow _ hn
  have m : w∈starDomain N := by simpa only [starDomain,Set.mem_ofPred_eq,pw] using sl
  have hd := (cutSchwarz_analytic h w m).hasStrictDerivAt
  rw [(cutSchwarz_deriv h m).deriv] at hd
  have e := hd.comp z (Complex.hasStrictDerivAt_cpow_const (c:=(N:ℂ)⁻¹) sz)
  refine ⟨_,?_,e⟩
  have hp := pars h
  rw [pw]
  exact mul_ne_zero (div_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos h).ne'))
    (mul_ne_zero (Complex.slitPlane_ne_zero sl) (pow_ne_zero _ (cutGauss_ne_zero hp.1 (by linarith [hp.2]) sl))))
    (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hn))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero sz))))

theorem isOpen_lowerImage {N : ℕ} (h : 2≤N) : IsOpen (lowerImage N) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨d,ne,hd⟩ := baseSchwarz_local_inverse h hz
  rw [←hd.map_nhds_eq ne]
  exact Filter.image_mem_map ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz)


theorem sector_rescale {N : ℕ} {w : ℂ} (hw : w∈fundamentalSector N) {r : ℝ} (hr : 0<r) :
    (r:ℂ)*w∈fundamentalSector N := by
  constructor
  · change ((r:ℂ)*w).im<0
    simpa only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] using mul_neg_of_pos_of_neg hr hw.1
  · change 0<((r:ℂ)*w*sideRotation N).im
    rw [mul_assoc];simpa only [sideRotation,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] using mul_pos hr hw.2

theorem sideHeight_neg {N : ℕ} (h : 2≤N) : sideHeight N<0 := by
  apply div_neg_of_neg_of_pos _ (phases h).1
  rw [bankPhase,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr one_ne_zero),Complex.log_neg_one,Complex.exp_im]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add,mul_neg,Real.sin_neg]
  have hp := pars h
  exact neg_lt_zero.mpr (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hp.1) (by nlinarith [Real.pi_pos,hp.2])))

theorem cayley_height_iff {w : ℂ} {c : ℝ} (hw : ‖w‖<1) :
    c<((1+w)/(1-w)).im ↔ c*Complex.normSq (1-w)<2*w.im := by
  have ne : (1:ℂ)-w≠0 := sub_ne_zero.mpr (fun e ↦ by simp [←e] at hw)
  rw [Complex.div_im,←sub_div,lt_div_iff₀ (Complex.normSq_pos.mpr ne)]
  simp only [Complex.sub_im,Complex.sub_re,Complex.add_re,Complex.add_im,Complex.one_im,Complex.one_re,zero_add,zero_sub]
  ring_nf

theorem triangle_rescale {N : ℕ} (h : 2≤N) {w : ℂ} (hw : w∈openTriangle N) {r : ℝ}
    (hr : 0<r) (sr : r≤1) : (r:ℂ)*w∈openTriangle N := by
  have n := hw.2.1
  have nr : ‖(r:ℂ)*w‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) sr).trans_lt n
  refine ⟨sector_rescale hw.1 hr,nr,(cayley_height_iff nr).2 ?_⟩
  have bd := (cayley_height_iff n).1 hw.2.2
  have eqn : Complex.normSq (1-(r:ℂ)*w)-r*Complex.normSq (1-w)
      = (1-r)*(1-r*Complex.normSq w) := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.one_im,Complex.one_re,zero_mul,sub_zero,add_zero];ring
  have sq : Complex.normSq w<1 := by rw [←Complex.sq_norm];nlinarith [norm_nonneg w]
  have pn : 0≤Complex.normSq w := Complex.normSq_nonneg _
  have comp : r*Complex.normSq (1-w) ≤ Complex.normSq (1-(r:ℂ)*w) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr sr) (sub_nonneg.mpr ((mul_le_of_le_one_left pn sr).trans sq.le))]
  have neg := sideHeight_neg h
  have c := mul_le_mul_of_nonpos_left comp neg.le
  have small := mul_lt_mul_of_pos_left bd hr
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  nlinarith

theorem pow_root_in_sector {N : ℕ} (h : 2≤N) {w : ℂ} (hw : w∈fundamentalSector N) :
    (w^N)^((N:ℂ)⁻¹)=w := by
  let θ := Real.pi/(N:ℝ)
  have nn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have pos : 0<θ := div_pos Real.pi_pos (zero_lt_one.trans nn)
  have less : θ<Real.pi := div_lt_self Real.pi_pos nn
  have sa := Complex.arg_neg_iff.mpr hw.1
  have b : 0<(w*sideRotation N).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.2.le) (fun e ↦ hw.2.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
  have e : (sideRotation N).arg=θ := by
    rw [sideRotation,Complex.arg_exp_mul_I,toIocMod_eq_self]
    exact ⟨by change -Real.pi<θ;linarith [Real.pi_pos],by change θ≤ -Real.pi+2*Real.pi;linarith⟩
  have nz : w≠0 := fun eq ↦ by have := hw.1;simp [eq] at this
  have nb : sideRotation N≠0 := Complex.exp_ne_zero ((θ:ℂ)*Complex.I)
  have domain : w.arg+(sideRotation N).arg∈Set.Ioc (-Real.pi) Real.pi := by
    rw [e];constructor <;> linarith [Complex.neg_pi_lt_arg w]
  rw [Complex.arg_mul nz nb domain,e] at b
  apply Complex.pow_cpow_nat_inv
  · change -θ<w.arg;linarith
  · exact sa.le.trans pos.le

theorem sector_isOpen (N : ℕ) : IsOpen (fundamentalSector N) :=
  (isOpen_lt Complex.continuous_im continuous_const).inter
    (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.mul continuous_const)))

theorem triangle_ray_near_zero {N : ℕ} (h : 2≤N) {w : ℂ} (hw : w∈fundamentalSector N) :
    ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), (r:ℂ)*w∈lowerImage N := by
  obtain ⟨f,f0,df,_,right,_⟩ := exists_inverse h
  have nz : w≠0 := fun eq ↦ by have := hw.1;simp [eq] at this
  let g := fun r : ℝ ↦ (r:ℂ)*w
  have tend : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have co : Continuous g := Complex.continuous_ofReal.mul continuous_const
    simpa [g] using (co.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have punct : Tendsto g (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨tend,
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r from self_mem_nhdsWithin).mono fun r hr ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') nz⟩
  have slope := df.hasDerivAt.tendsto_slope_zero.comp punct
  have lim : Tendsto (fun r : ℝ ↦ w*((g r)⁻¹*f (g r))) (𝓝[>] 0) (𝓝 (w*(scale N:ℂ))) := by
    simpa only [Function.comp_apply,f0,zero_add,sub_zero,smul_eq_mul] using slope.const_mul w
  have start : w*(scale N:ℂ)∈fundamentalSector N := mul_comm w _ ▸ sector_rescale hw (scale_pos h)
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), f (g r)∈ball (0:ℂ) 1 :=
    (show Tendsto (f ∘ g) (𝓝[>] 0) (𝓝 0) by simpa [f0] using df.hasDerivAt.continuousAt.tendsto.comp tend) (ball_mem_nhds 0 one_pos)
  filter_upwards [self_mem_nhdsWithin,lim ((sector_isOpen N).mem_nhds start),tend.eventually right,small] with r hr mem eqn small
  have sec := sector_rescale mem hr
  change (r:ℂ)*(w*((g r)⁻¹*f (g r)))∈fundamentalSector N at sec
  rw [show (r:ℂ)*(w*((g r)⁻¹*f (g r)))=f (g r) by
    change (r:ℂ)*(w*(((r:ℂ)*w)⁻¹*f (g r)))=_
    rw [←mul_assoc,←mul_assoc,mul_inv_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) nz),one_mul]] at sec
  refine ⟨f (g r)^N,sector_im_pow_neg h sec,?_⟩
  rw [baseSchwarz,pow_root_in_sector h sec,cutSchwarz_eq h small]
  exact eqn


/-- The normalized Schwarz map covers every point inside the fundamental
hyperbolic triangle. Its inverse is obtained on the actual lower half-plane. -/
theorem triangle_surjective {N : ℕ} (h : 2≤N) {w : ℂ} (hw : w∈openTriangle N) :
    ∃ z : ℂ, z.im<0 ∧ baseSchwarz N z=w := by
  let I := Ioc (0:ℝ) 1
  let g := fun r : I ↦ ((r:ℝ):ℂ)*w
  have gc : Continuous g := (Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const
  let V := g ⁻¹' lowerImage N
  have op : IsOpen V := (isOpen_lowerImage h).preimage gc
  have cl : IsClosed V := by
    apply closure_subset_iff_isClosed.mp
    intro r mem
    exact triangle_in_image_of_mem_closure h (triangle_rescale h hw r.2.1 r.2.2) (gc.closure_preimage_subset (lowerImage N) mem)
  have ch : IsClopen V := ⟨cl,op⟩
  have init := triangle_ray_near_zero h hw.1
  have lo : ∀ᶠ r : ℝ in 𝓝[>] 0, r∈I := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with r hr sr
    exact ⟨hr,sr.le⟩
  obtain ⟨r,hr,v⟩ := (lo.and init).exists
  have vl : V.Nonempty := ⟨⟨r,hr⟩,v⟩
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have one : (⟨1,zero_lt_one,le_rfl⟩ : I) ∈ V := ch.eq_univ vl ▸ trivial
  change w∈lowerImage N
  simpa [V,g] using one



theorem root_in_sector {N : ℕ} (h : 2≤N) {x : ℂ} (hx : x.im<0) :
    x^((N:ℂ)⁻¹)∈fundamentalSector N := by
  let θ := Real.pi/(N:ℝ)
  let a := x.arg/(N:ℝ)
  let e := x.log*(N:ℂ)⁻¹
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have gt : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have xx : x≠0 := by intro k;simp [k] at hx
  have ang : e.im=a := by
    rw [show e=x.log*((((N:ℝ)⁻¹:ℝ):ℂ)) by simp [e],Complex.mul_im]
    simp only [Complex.ofReal_im,Complex.ofReal_re,Complex.log_im,mul_zero,zero_add,a,div_eq_mul_inv]
  have lo : -θ<a := by
    dsimp [θ,a];rw [←neg_div];exact div_lt_div_of_pos_right (Complex.neg_pi_lt_arg x) np
  have hi : a<0 := div_neg_of_neg_of_pos (Complex.arg_neg_iff.mpr hx) np
  have sm : θ<Real.pi := div_lt_self Real.pi_pos gt
  rw [Complex.cpow_def_of_ne_zero xx]
  constructor
  · change (Complex.exp e).im<0
    rw [Complex.exp_im,ang]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt hi (by linarith))
  · change 0<(Complex.exp e*Complex.exp ((θ:ℂ)*Complex.I)).im
    rw [←Complex.exp_add,Complex.exp_im,Complex.add_im,ang]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem baseSchwarz_injective {N : ℕ} (h : 2≤N) : Set.InjOn (baseSchwarz N) {z : ℂ|z.im<0} := by
  intro x hx y hy equal
  have he := fundamental_univalence h (root_in_sector h hx) (root_in_sector h hy) equal
  simpa only [Complex.cpow_nat_inv_pow _ (show N≠0 by omega)] using congrArg (fun t : ℂ ↦ t^N) he

/-- The inverse in the base coordinate, on the open image of the lower half-plane. -/
def inverseBase (N : ℕ) (w : ℂ) : ℂ :=
  open Classical in if m : w∈lowerImage N then Classical.choose m else 0

theorem inverseBase_spec {N : ℕ} {w : ℂ} (m : w∈lowerImage N) :
    (inverseBase N w).im<0 ∧ baseSchwarz N (inverseBase N w)=w := by
  simpa [inverseBase,m] using Classical.choose_spec m

theorem inverseBase_left {N : ℕ} (h : 2≤N) {x : ℂ} (hx : x.im<0) :
    inverseBase N (baseSchwarz N x)=x := by
  have sx := inverseBase_spec (show baseSchwarz N x∈lowerImage N from ⟨x,hx,rfl⟩)
  exact baseSchwarz_injective h sx.1 hx sx.2

theorem inverseBase_analytic {N : ℕ} (h : 2≤N) : AnalyticOnNhd ℂ (inverseBase N) (lowerImage N) := by
  intro w hw
  have spec := inverseBase_spec hw
  let z := inverseBase N w
  have low : z.im<0 := spec.1
  have op : IsOpen {z : ℂ | z.im<0} := isOpen_lt Complex.continuous_im continuous_const
  have ln : ∀ᶠ t in 𝓝 z, t.im<0 := op.mem_nhds low
  have an := (bankChart_analytic_lower h z low).congr (ln.mono fun _ ht ↦ (baseSchwarz_eq_bankChart h ht).symm)
  obtain ⟨d,dn,hd⟩ := baseSchwarz_local_inverse h low
  have iso := (analyticAt_comp_iff_of_deriv_ne_zero (g:=inverseBase N) an (hd.hasDerivAt.deriv ▸ dn))
  rw [←spec.2]
  apply iso.mp
  exact analyticAt_id.congr (ln.mono fun _ ht ↦ (inverseBase_left h ht).symm)

/-- The branch in the original punctured-plane coordinate. -/
def triangleInverse (N : ℕ) (w : ℂ) : ℂ := (inverseBase N w)^((N:ℂ)⁻¹)

theorem triangleInverse_analytic {N : ℕ} (h : 2≤N) :
    AnalyticOnNhd ℂ (triangleInverse N) (lowerImage N) := by
  intro w hw
  exact (inverseBase_analytic h w hw).cpow analyticAt_const (Complex.mem_slitPlane_iff.mpr (Or.inr (inverseBase_spec hw).1.ne))

theorem triangleInverse_spec {N : ℕ} (h : 2≤N) {w : ℂ} (hw : w∈lowerImage N) :
    triangleInverse N w∈fundamentalSector N ∧ cutSchwarz N (triangleInverse N w)=w ∧
    (triangleInverse N w)^N≠1 := by
  have v := inverseBase_spec hw
  refine ⟨root_in_sector h v.1,v.2,?_⟩
  rw [triangleInverse,Complex.cpow_nat_inv_pow _ (by omega)]
  intro e
  have ne := v.1;simp [e] at ne

end OggCES.CDT.Schwarz
