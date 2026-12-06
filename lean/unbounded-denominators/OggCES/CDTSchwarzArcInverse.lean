module
public import OggCES.CDTSchwarzRadialInverse
/-! The analytic inverse intertwines the first geodesic mirror with complex conjugation. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

theorem baseSchwarz_above_arc {N : ℕ} (h : 2≤N) {z : ℂ} (hz : z.im<0) :
    sideHeight N < ((1+baseSchwarz N z)/(1-baseSchwarz N z)).im := by
  let a := lower N
  let q := bankPhase a
  let E := eulerIntegral a (1-a) (-(1-a))
  let A := E z⁻¹
  let B := E (1-z⁻¹)
  have facts := qfacts h hz
  have nb : B≠0 := facts.1
  have pi : 0<(A/B).im := facts.2.2.1
  have nd : A+q*B≠0 := facts.2.2.2
  have pr : 0<q.re := (phases h).1
  have eqn : (1+baseSchwarz N z)/(1-baseSchwarz N z)=(A/B)/(q.re:ℂ)+((q.im/q.re:ℝ):ℂ)*Complex.I := by
    rw [baseSchwarz_eq_bankChart h hz]
    change (1+(A+bankPhase (upper N)*B)/(A+q*B))/(1-(A+bankPhase (upper N)*B)/(A+q*B))=_
    rw [(phases h).2,one_add_div nd,one_sub_div nd,div_div_div_cancel_right₀ nd]
    have df : (A+q*B)-(A+(-conj q)*B)=2*(q.re:ℂ)*B := by
      have c := Complex.add_conj q
      push_cast at c
      linear_combination B*c
    have sm : (A+q*B)+(A+(-conj q)*B)=2*A+2*(q.im:ℂ)*Complex.I*B := by
      have c : q-conj q=2*(q.im:ℂ)*Complex.I := by apply Complex.ext <;> simp;ring
      linear_combination B*c
    rw [df,sm]
    push_cast
    field_simp [nb,Complex.ofReal_ne_zero.mpr pr.ne']
  rw [eqn]
  have ev : ((A/B)/(q.re:ℂ)).im = (A/B).im/q.re := by rw [Complex.div_ofReal_im]
  change q.im/q.re < _
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,mul_one,zero_mul,add_zero,ev]
  linarith [div_pos pi pr]

private theorem weak_closed (N : ℕ) : IsClosed {z : ℂ| weakSector N z} :=
  (isClosed_le Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_im.comp (continuous_id.mul continuous_const)))

private theorem weak_limit {N : ℕ} {z : ℂ} (mz : z∈closure (fundamentalSector N)) : weakSector N z :=
by
  change z∈{t | weakSector N t}
  rw [←(weak_closed N).closure_eq]
  exact closure_mono (show fundamentalSector N⊆{t | weakSector N t} from fun _ hz ↦ ⟨hz.1.le,hz.2.le⟩) mz

private theorem ray_geometry {N : ℕ} (h : 2≤N) {w : ℂ} (dw : ‖w‖<1) (ww : weakSector N w)
    (axis : w.im=0 ∨ (w*sideRotation N).im=0) : 0<sidePower (firstCenter N h) w := by
  let θ := polygonAngle N
  have np : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have ps : 0<θ := div_pos Real.pi_pos (zero_lt_one.trans np)
  have st : θ<Real.pi := div_lt_self Real.pi_pos np
  have si (a : ℝ) : (circlePoint a).im=Real.sin a := by rw [circlePoint,Complex.exp_mul_I];simp [Complex.sin_ofReal_re]
  have sp := Real.sin_pos_of_pos_of_lt_pi ps st
  have rot : sideRotation N=circlePoint θ := rfl
  have inv : circlePoint (-θ)*circlePoint θ=1 := by rw [←circlePoint_add,neg_add_cancel];simp [circlePoint]
  rcases axis with a|a
  · have re : (w.re:ℂ)=w := Complex.ext rfl a.symm
    have cmp := ww.2
    rw [rot,Complex.mul_im,a,zero_mul,add_zero,si] at cmp
    have pos := nonneg_of_mul_nonneg_left cmp sp
    have sm : w.re<1 := (Complex.re_le_norm _).trans_lt dw
    simpa only [re,firstCenter] using (radius_strict h pos sm ⟨0,by omega⟩)
  · let r := (w*sideRotation N).re
    have re : (r:ℂ)=w*sideRotation N := Complex.ext rfl a.symm
    have target : circlePoint (-θ)*(r:ℂ)=w := by rw [re,rot,mul_left_comm,inv,mul_one]
    have cmp := ww.1
    rw [←target,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,si,Real.sin_neg,neg_mul,neg_nonpos] at cmp
    have pos := nonneg_of_mul_nonneg_right cmp sp
    have sm : r<1 := by
      apply (Complex.re_le_norm _).trans_lt
      simpa only [rot,norm_mul,norm_circlePoint,mul_one] using dw
    have v := opposite_radius_strict h pos sm
    change 0<sidePower (firstCenter N h) (circlePoint (-θ)*(r:ℂ)) at v
    rwa [target] at v

private theorem cut_axis {N : ℕ} {u : ℂ} {x : ℝ} (pw : u^N=(x:ℂ))
    (axis : u.im=0 ∨ (u*sideRotation N).im=0) :
    (cutSchwarz N u).im=0 ∨ (cutSchwarz N u*sideRotation N).im=0 := by
  let A := fun a : ℝ ↦ ∫ t : ℝ, (1-t*x)⁻¹ ∂gaussMeasure a
  have re (a : ℝ) : cutGauss a (x:ℂ)=(A a:ℂ) := by
    dsimp only [cutGauss,A];rw [←integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun _ ↦ by push_cast;rfl)
  let b := (scale N)⁻¹*(A (upper N)/A (lower N))
  have eqn : cutSchwarz N u=(b:ℂ)*u := by
    rw [cutSchwarz,pw,re,re];dsimp only [b];push_cast;ring
  rcases axis with ax|ax
  · left;rw [eqn,Complex.mul_im,ax];simp
  · right;rw [eqn,mul_assoc,Complex.mul_im,ax];simp

/-- Every point on the fundamental exterior side inside the disk comes
from the ordinary positive real cut of the hypergeometric equation. -/
theorem arc_has_bank_source {N : ℕ} (h : 2≤N) {w : ℂ} (dw : ‖w‖<1)
    (mem : w∈closure (openTriangle N)) (edge : sidePower (firstCenter N h) w=0) :
    ∃ (x : ℝ) (y : ℕ→ℂ), 1<x ∧ w=bankChart N (x:ℂ) ∧
      (∀ n, y n∈openTriangle N) ∧ Tendsto y atTop (𝓝 w) ∧ Tendsto (inverseBase N ∘ y) atTop (𝓝 (x:ℂ)) := by
  obtain ⟨v,tri,lim⟩ := mem_closure_iff_seq_limit.mp mem
  obtain ⟨u,φ,inc,cv,n1⟩ := inverse_source_subsequence h dw tri lim
  let y := v ∘ φ
  have yt (n : ℕ) : y n∈openTriangle N := tri (φ n)
  have yl : Tendsto y atTop (𝓝 w) := lim.comp inc.tendsto_atTop
  have uc : Tendsto (triangleInverse N ∘ y) atTop (𝓝 u) := cv
  have hn : N≠0 := by omega
  let x := u^N
  have xc : Tendsto (inverseBase N ∘ y) atTop (𝓝 x) := by
    simpa only [triangleInverse,Complex.cpow_nat_inv_pow _ hn,Function.comp_def] using uc.pow N
  have xu : x.im≤0 := le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp xc)
    (.of_forall fun n ↦ (inverseBase_spec (triangle_surjective h (yt n))).1.le)
  have xz : x.im=0 := by
    apply le_antisymm xu
    by_contra! neg
    have cw := (bankChart_analytic_lower h x neg).continuousAt
    have eqn : bankChart N x=w := tendsto_nhds_unique ((cw.tendsto.comp xc).congr' (.of_forall fun n ↦
      (baseSchwarz_eq_bankChart h (inverseBase_spec (triangle_surjective h (yt n))).1).symm.trans
        (inverseBase_spec (triangle_surjective h (yt n))).2)) yl
    have outside := baseSchwarz_above_arc h neg
    rw [baseSchwarz_eq_bankChart h neg,eqn] at outside
    exact ((cayley_side_power h dw).mpr outside).ne' edge
  have realx : (x.re:ℂ)=x := Complex.ext rfl xz.symm
  have gt : 1<x.re := by
    by_contra! bad
    have sx : x.re<1 := lt_of_le_of_ne bad fun e ↦ n1 (by rw [show u^N=x from rfl,←realx,e,Complex.ofReal_one])
    have us : u∈starDomain N := by
      change x∈slitDomain
      rw [←realx];exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr sx))
    have wf : cutSchwarz N u=w := tendsto_nhds_unique
      (((cutSchwarz_analytic h u us).continuousAt.tendsto.comp uc).congr' (.of_forall fun n ↦
        (triangleInverse_spec h (triangle_surjective h (yt n))).2.1)) yl
    have wu : weakSector N u := (weak_closed N).mem_of_tendsto uc (.of_forall fun n ↦
      ⟨(triangleInverse_spec h (triangle_surjective h (yt n))).1.1.le,(triangleInverse_spec h (triangle_surjective h (yt n))).1.2.le⟩)
    have ww := weak_limit (closure_mono (show openTriangle N⊆fundamentalSector N from fun _ t ↦ t.1) mem)
    have ax : u.im=0 ∨ (u*sideRotation N).im=0 := by
      by_contra! nr
      have strict : u∈fundamentalSector N := ⟨lt_of_le_of_ne wu.1 nr.1,lt_of_le_of_ne wu.2 nr.2.symm⟩
      exact (sector_im_pow_neg h strict).ne xz
    have wa := cut_axis realx.symm ax
    rw [wf] at wa
    exact (ray_geometry h dw ww wa).ne' edge
  have xr : Tendsto (inverseBase N ∘ y) atTop (𝓝 (x.re:ℂ)) := realx ▸ xc
  have cw := (bankChart_analytic h gt).continuousAt
  have eqn := tendsto_nhds_unique ((cw.tendsto.comp xr).congr' (.of_forall fun n ↦
      (baseSchwarz_eq_bankChart h (inverseBase_spec (triangle_surjective h (yt n))).1).symm.trans
        (inverseBase_spec (triangle_surjective h (yt n))).2)) yl
  exact ⟨x.re,y,gt,eqn.symm,yt,yl,xr⟩

/-- The local inverse at any finite point of the outer side realizes the
actual antiholomorphic side identification with complex conjugation. -/
theorem closedInverse_arc_reflection {N : ℕ} (h : 2≤N) {w : ℂ} (dw : ‖w‖<1)
    (mem : w∈closure (openTriangle N)) (edge : sidePower (firstCenter N h) w=0) :
    ∃ F : ℂ→ℂ, AnalyticAt ℂ F w ∧ deriv F w≠0 ∧ (F w)^N≠1 ∧
      F=ᶠ[𝓝[closure (openTriangle N)] w] closedInverse N ∧
      ∀ᶠ t in 𝓝 w, F (sideReflection (firstCenter N h) t)=conj (F t) := by
  obtain ⟨x,y,hx,cb,tri,yl,cv⟩ := arc_has_bank_source h dw mem edge
  have an := bankChart_analytic h hx
  have nz := bankChart_deriv_ne_zero h hx
  let G := an.hasStrictDerivAt.localInverse _ _ _ nz
  have ga : AnalyticAt ℂ G w := cb.symm ▸ an.analyticAt_localInverse nz
  have left : ∀ᶠ t in 𝓝 (x:ℂ), G (bankChart N t)=t := an.hasStrictDerivAt.eventually_left_inverse nz
  have right : ∀ᶠ t in 𝓝 w, bankChart N (G t)=t := cb.symm ▸ an.hasStrictDerivAt.eventually_right_inverse nz
  have gv : G w=(x:ℂ) := by simpa only [←cb] using left.self_of_nhds
  have gd : deriv G w≠0 := by
    have hd := an.hasStrictDerivAt.to_localInverse nz
    change HasStrictDerivAt G _ _ at hd
    rw [←cb] at hd
    rw [hd.hasDerivAt.deriv];exact inv_ne_zero nz
  let k : ℂ := (N:ℂ)⁻¹
  let F := fun t ↦ (G t)^k
  have safe : G w∈Complex.slitPlane := gv ▸ Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans hx))
  have fa : AnalyticAt ℂ F w := ga.cpow analyticAt_const safe
  refine ⟨F,fa,?_,?_,closedInverse_chart_agrees fa (boundary_germ_agreement h dw fa ?_),?_⟩
  · have d := (Complex.hasStrictDerivAt_cpow_const (c:=k) safe).hasDerivAt.comp w ga.differentiableAt.hasDerivAt
    rw [show deriv F w=_ from d.deriv]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero safe)))) gd
  · change (G w ^ (N:ℂ)⁻¹)^N≠1
    rw [Complex.cpow_nat_inv_pow _ (by omega),gv];exact_mod_cast hx.ne'
  · obtain ⟨U,sub,op,memx⟩ := _root_.mem_nhds_iff.mp left
    apply yl.frequently
    apply Eventually.frequently
    filter_upwards [cv (op.mem_nhds memx)] with n hn
    refine ⟨tri n,?_⟩
    have m := triangle_surjective h (tri n)
    have ir := (inverseBase_analytic h (y n) m).continuousAt
    filter_upwards [ir.preimage_mem_nhds (op.mem_nhds hn),(isOpen_lowerImage h).mem_nhds m] with t near inside
    have sp := inverseBase_spec inside
    have e : G (bankChart N (inverseBase N t))=inverseBase N t := sub near
    rw [←baseSchwarz_eq_bankChart h sp.1,sp.2] at e
    exact congrArg (fun z : ℂ ↦ z^k) e
  · have cg : Tendsto (fun t ↦ conj (G t)) (𝓝 w) (𝓝 (x:ℂ)) := by
      simpa only [Function.comp_def,gv,Complex.conj_ofReal] using Complex.continuous_conj.continuousAt.tendsto.comp ga.continuousAt.tendsto
    have gn : ∀ᶠ t in 𝓝 w, 0<(G t).re := by
      apply (Complex.continuous_re.continuousAt.tendsto.comp ga.continuousAt.tendsto).eventually_const_lt
      rw [gv];exact zero_lt_one.trans hx
    have kr : conj k=k := by simp [k]
    filter_upwards [cg.eventually left,cg.eventually (bankChart_side_reflection h hx),right,gn] with t gl mirror gr positive
    simp only [starRingEnd_self_apply,gr] at mirror
    change (G (sideReflection (firstCenter N h) t))^k=conj ((G t)^k)
    rw [←mirror,gl]
    simpa only [kr] using Complex.conj_cpow (G t) k (fun eqn ↦ (not_lt_of_ge positive.le) (Complex.arg_eq_pi_iff.mp eqn).1)

end OggCES.CDT.Schwarz
