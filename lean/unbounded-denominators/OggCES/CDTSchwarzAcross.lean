module
public import OggCES.CDTSchwarzSeam
public import Mathlib.Analysis.Calculus.Deriv.Star
/-! Analytic continuation of the actual Schwarz map through the lower
bank along the ordinary cut (1,∞). -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open ProbabilityTheory MeasureTheory Filter Set Metric
open scoped Topology NNReal ComplexConjugate

/-- The developing function expressed in the Gauss equation's x-coordinate. -/
def baseSchwarz (N : ℕ) (z : ℂ) : ℂ := cutSchwarz N (z^((N:ℂ)⁻¹))

/-- Ordinary chart for the branch across the lower bank. -/
def bankChart (N : ℕ) (z : ℂ) : ℂ :=
  let a := lower N
  let E := eulerIntegral a (1-a) (-(1-a))
  (E z⁻¹+bankPhase (upper N)*E (1-z⁻¹))/(E z⁻¹+bankPhase a*E (1-z⁻¹))

private theorem low {N : ℕ} (h : 2≤N) : 0<lower N ∧ lower N<1/2 := by
  have p := inv_lt_one_of_one_lt₀ (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega))
  have q : 0<(N:ℝ)⁻¹ := by positivity
  unfold lower
  exact ⟨by linarith,by linarith⟩

private theorem kernel_real {a d : ℝ} (hd : 0<d) (sd : d<1) :
    eulerIntegral a (1-a) (-(1-a)) (d:ℂ) = (edgeKernel a d:ℂ) := by
  rw [eulerIntegral,edgeKernel,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [beta_ae a (1-a)] with t ht
  have p : 0≤1-t*d := by linarith [mul_le_of_le_one_left hd.le ht.2.le]
  rw [←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_cpow p,Real.rpow_neg p,one_div]

private theorem denominator {N : ℕ} (h : 2≤N) {d : ℝ} (hd : 0<d) (sd : d<1) :
    (edgeKernel (lower N) d:ℂ)+bankPhase (lower N)*(edgeKernel (lower N) (1-d):ℂ) ≠ 0 := by
  intro ze
  have hp := low h
  have p := edgeKernel_pos hp.1 (by linarith [hp.2]) hd sd
  have p' := edgeKernel_pos hp.1 (by linarith [hp.2]) (sub_pos.mpr sd) (by linarith)
  have cs : 0<(bankPhase (lower N)).re := by
    rw [bankPhase,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr one_ne_zero),Complex.log_neg_one,Complex.exp_re]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,mul_one,sub_zero,zero_add]
    apply mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo _)
    constructor <;> nlinarith [hp.1,hp.2,Real.pi_pos]
  have absurd := congrArg Complex.re ze
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.zero_re] at absurd
  linarith [mul_pos cs p']

theorem bankChart_real {N : ℕ} {x : ℝ} (hx : 1<x) :
    bankChart N (x:ℂ) = thirdEdge N x⁻¹ := by
  have p : 0<x⁻¹ := inv_pos.mpr (by linarith)
  have s : x⁻¹<1 := inv_lt_one_of_one_lt₀ hx
  simp only [bankChart,thirdEdge,←Complex.ofReal_inv,←Complex.ofReal_one,←Complex.ofReal_sub,kernel_real p s,
    kernel_real (sub_pos.mpr s) (by linarith : 1-x⁻¹<1)]

theorem bankChart_analytic {N : ℕ} (h : 2≤N) {x : ℝ} (hx : 1<x) : AnalyticAt ℂ (bankChart N) (x:ℂ) := by
  have p : 0<x⁻¹ := inv_pos.mpr (by linarith)
  have s : x⁻¹<1 := inv_lt_one_of_one_lt₀ hx
  have p' : 0<1-x⁻¹ := sub_pos.mpr s
  have s' : 1-x⁻¹<1 := by linarith
  have hf := eulerIntegral_analytic (low h).1 (by linarith [(low h).2] : 0<1-lower N) (-(1-lower N))
  have atq {d : ℝ} (sd : d<1) : (d:ℂ)∈slitDomain :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp;linarith))
  have inv : AnalyticAt ℂ (fun t : ℂ ↦ t⁻¹) (x:ℂ) := analyticAt_id.inv (Complex.ofReal_ne_zero.mpr (by linarith))
  have A := hf _ (atq s)
  have B := hf _ (atq s')
  rw [Complex.ofReal_inv] at A
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv] at B
  have hA := A.comp (f:=fun t : ℂ ↦ t⁻¹) inv
  have hB := B.comp (f:=fun t : ℂ ↦ 1-t⁻¹) (analyticAt_const.sub inv)
  apply (hA.add (analyticAt_const.mul hB)).div (hA.add (analyticAt_const.mul hB))
  simpa only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,←Complex.ofReal_inv,←Complex.ofReal_one,←Complex.ofReal_sub,kernel_real p s,kernel_real p' s']
    using denominator h p s

private def slopeFactor (N : ℕ) (z : ℂ) : ℂ :=
  ((scale N:ℂ)⁻¹*((N:ℂ)⁻¹*z^((N:ℂ)⁻¹-1)))/(1-z)

private theorem base_deriv {N : ℕ} (h : 2≤N) {z : ℂ} (pos : 0<z.re) (bank : z.im<0) :
    HasDerivAt (baseSchwarz N) (slopeFactor N z/(cutGauss (lower N) z)^2) z := by
  have hn : N≠0 := by omega
  have sl : z∈slitDomain := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [bank.ne]))
  have m : z^((N:ℂ)⁻¹)∈starDomain N := by simpa only [starDomain,Set.mem_ofPred_eq,Complex.cpow_nat_inv_pow _ hn] using sl
  have der := (cutSchwarz_deriv h m).comp z ((hasDerivAt_id z).cpow_const (c:=(N:ℂ)⁻¹) (Complex.mem_slitPlane_iff.mpr (Or.inl pos)))
  apply der.congr_deriv
  simp only [slopeFactor,Complex.cpow_nat_inv_pow _ hn,id_eq,mul_one,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Through every regular point x>1 of the cut the branch has a genuine
holomorphic continuation given by the common-period chart. -/
theorem baseSchwarz_across_bank {N : ℕ} (h : 2≤N) {x : ℝ} (hx : 1<x) :
    AnalyticAt ℂ (bankChart N) (x:ℂ) ∧
    baseSchwarz N =ᶠ[𝓝[{z : ℂ | z.im<0}] (x:ℂ)] bankChart N := by
  have H := bankChart_analytic h hx
  refine ⟨H,?_⟩
  have hp := low h
  let a := lower N
  let bound := (1+(‖(x:ℂ)‖+1))^(-a)*Real.cos (Real.pi*a)
  have pb : 0<bound := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.cos_pos_of_mem_Ioo ⟨by dsimp [a];nlinarith [hp.1,Real.pi_pos],by dsimp [a];nlinarith [hp.2,Real.pi_pos]⟩)
  have ns : (1:ℂ)-(x:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hx.ne)
  have hol : AnalyticAt ℂ (slopeFactor N) (x:ℂ) := by
    apply (analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using (zero_lt_one.trans hx))))))).div
      (analyticAt_const.sub analyticAt_id) ns
  let L := ‖slopeFactor N (x:ℂ)‖+1
  have ds : ∀ᶠ z in 𝓝 (x:ℂ), ‖slopeFactor N z‖<L := hol.continuousAt.norm.tendsto.eventually_lt_const (by dsimp [L];linarith)
  have hn : ∀ᶠ z in 𝓝 (x:ℂ), ‖z‖<‖(x:ℂ)‖+1 := continuous_norm.continuousAt.tendsto.eventually_lt_const (by linarith)
  have hRe : ∀ᶠ z in 𝓝 (x:ℂ), 1<z.re := Complex.continuous_re.continuousAt.tendsto.eventually_const_lt hx
  obtain ⟨C,T,ht,lipT⟩ := H.contDiffAt.exists_lipschitzOnWith
  have event := ds.and (hn.and (hRe.and (H.eventually_analyticAt.and ht)))
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp event
  let U := ball (x:ℂ) r ∩ {z : ℂ | z.im<0}
  have D (z : ℂ) (hz : z∈U) := base_deriv h (zero_lt_one.trans (inc hz.1).2.2.1) hz.2
  have lpos : 0<L := by dsimp [L];positivity
  let K := Real.toNNReal (L/bound^2)
  have cv : Convex ℝ U := (convex_ball (x:ℂ) r).inter (convex_halfSpace_lt Complex.imLm.isLinear 0)
  have lip : LipschitzOnWith K (baseSchwarz N) U := by
    apply cv.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (fun z hz ↦ (D z hz).hasDerivWithinAt)
    intro z hz
    rw [←NNReal.coe_le_coe]
    change ‖slopeFactor N z/(cutGauss a z)^2‖ ≤ (K:ℝ)
    rw [Real.coe_toNNReal _ (div_nonneg lpos.le (sq_nonneg _)),norm_div,norm_pow]
    have sz : z∈slitDomain := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [show z.im≠0 from ne_of_lt hz.2]))
    have b : bound≤‖cutGauss a z‖ := by
      refine le_trans ?_ ((cutGauss_sector_bound hp.1 hp.2 sz).trans (Complex.re_le_norm _))
      apply mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(inc hz.1).2.1]) (neg_nonpos.mpr hp.1.le))
      exact (Real.cos_pos_of_mem_Ioo ⟨by dsimp [a];nlinarith [hp.1,Real.pi_pos],by dsimp [a];nlinarith [hp.2,Real.pi_pos]⟩).le
    exact div_le_div₀ lpos.le (inc hz.1).1.le (sq_pos_of_pos pb) (pow_le_pow_left₀ pb.le b 2)
  have valid := eq_zero_of_lipschitz_trace rp (f:=baseSchwarz N-bankChart N) (fun z hz ↦
    (D z hz).differentiableAt.differentiableWithinAt.sub ((inc hz.1).2.2.2.1.differentiableAt.differentiableWithinAt))
    (lip.sub (lipT.mono (fun _ hz ↦ (inc hz.1).2.2.2.2))) (by
      intro b hb
      have hb' : 1<b := (inc hb).2.2.1
      have p : 0<b⁻¹ := inv_pos.mpr (by linarith)
      have s := inv_lt_one_of_one_lt₀ hb'
      have left := cutSchwarz_third_edge h p s
      rw [inv_inv,←bankChart_real hb'] at left
      have rt : Tendsto (fun y : ℝ ↦ (b:ℂ)-y*Complex.I) (𝓝[>] 0) (𝓝 (b:ℂ)) := by
        simpa using ((show Continuous (fun y : ℝ ↦ (b:ℂ)-y*Complex.I) by fun_prop).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [sub_self,baseSchwarz,Pi.sub_apply,Function.comp_def] using left.sub ((bankChart_analytic h hb').continuousAt.tendsto.comp rt))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x:ℂ) rp)] with z hz memb
  exact sub_eq_zero.mp (valid ⟨memb,hz⟩)

/-- Local univalence also holds on the ordinary points of the cut itself. -/
theorem bankChart_deriv_ne_zero {N : ℕ} (h : 2≤N) {x : ℝ} (hx : 1<x) :
    deriv (bankChart N) (x:ℂ) ≠ 0 := by
  let a := lower N
  have hp := low h
  have sa : a<1 := by dsimp [a];linarith [hp.2]
  have px : 0<x⁻¹ := inv_pos.mpr (by linarith)
  have sx : x⁻¹<1 := inv_lt_one_of_one_lt₀ hx
  let C : ℂ := ((beta a (1-a)/beta a a*(x⁻¹)^a:ℝ):ℂ)*
    ((edgeKernel a x⁻¹:ℂ)+bankPhase a*(edgeKernel a (1-x⁻¹):ℂ))
  have nc : C≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_pos (div_pos (beta_pos hp.1 (sub_pos.mpr sa)) (beta_pos hp.1 hp.1)) (Real.rpow_pos_of_pos px _)).ne')
    (denominator h px sx)
  let s := fun y : ℝ ↦ (x:ℂ)-y*Complex.I
  have ts : Tendsto s (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    simpa [s] using ((show Continuous s by dsimp [s];fun_prop).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have neg : ∀ᶠ y in 𝓝[>] (0:ℝ), (s y).im<0 := by
    filter_upwards [self_mem_nhdsWithin] with y pos
    simpa [s] using (neg_lt_zero.mpr pos)
  have tsb : Tendsto s (𝓝[>] 0) (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) := tendsto_nhdsWithin_iff.mpr ⟨ts,neg⟩
  have tv := cutGauss_lower_bank hp.1 sa px sx
  rw [inv_inv] at tv
  change Tendsto (fun y ↦ cutGauss a (s y)) (𝓝[>] 0) (𝓝 C) at tv
  have ns : (1:ℂ)-(x:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hx.ne)
  have sl : (x:ℂ)∈Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr (zero_lt_one.trans hx)
  have nslope : slopeFactor N (x:ℂ) ≠ 0 := by
    apply div_ne_zero _ ns
    apply mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos h).ne'))
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))) (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero sl)))
  have slope : AnalyticAt ℂ (slopeFactor N) (x:ℂ) :=
    (analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const sl))).div
      (analyticAt_const.sub analyticAt_id) ns
  have lim := (slope.continuousAt.tendsto.comp ts).div (tv.pow 2) (pow_ne_zero _ nc)
  have ch := baseSchwarz_across_bank h hx
  have T := ch.1.deriv.continuousAt.tendsto.comp ts
  have op : IsOpen {z : ℂ | z.im<0} := isOpen_lt Complex.continuous_im continuous_const
  have same : deriv (baseSchwarz N) =ᶠ[𝓝[{z : ℂ | z.im<0}] (x:ℂ)] deriv (bankChart N) := by
    have e := eventually_nhdsWithin_iff.mp ch.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds e.eventually_nhds,self_mem_nhdsWithin] with z hz bank
    have samez : baseSchwarz N =ᶠ[𝓝 z] bankChart N := (hz.and (op.mem_nhds bank)).mono fun w ⟨eqn,inb⟩ ↦ eqn inb
    exact samez.deriv_eq
  have result := tendsto_nhds_unique_of_eventuallyEq T lim (by
    filter_upwards [tsb same,neg,ts (Complex.continuous_re.continuousAt.tendsto.eventually_const_lt (zero_lt_one.trans hx))] with y eqn n p
    exact eqn.symm.trans (base_deriv h p n).deriv)
  rw [result]
  exact div_ne_zero nslope (pow_ne_zero _ nc)

/-- The Schwarz reflection law through the third side, in the Cayley
half-plane where its geodesic is horizontal. -/
theorem bankChart_reflection {N : ℕ} (h : 2≤N) {x : ℝ} (hx : 1<x) :
    let W := fun z ↦ (1+bankChart N z)/(1-bankChart N z)
    let q := bankPhase (lower N)
    ∀ᶠ z : ℂ in 𝓝 (x:ℂ), W z = conj (W (conj z))+2*((q.im/q.re:ℝ):ℂ)*Complex.I := by
  let W := fun z ↦ (1+bankChart N z)/(1-bankChart N z)
  let q := bankPhase (lower N)
  let c : ℂ := 2*((q.im/q.re:ℝ):ℂ)*Complex.I
  have H := bankChart_analytic h hx
  have nd : 1-bankChart N (x:ℂ)≠0 := by
    have v := thirdEdge_norm_lt_one h (inv_pos.mpr (zero_lt_one.trans hx)) (inv_lt_one_of_one_lt₀ hx)
    rw [←bankChart_real hx] at v
    intro e
    rw [←sub_eq_zero.mp e,norm_one] at v
    exact (lt_irrefl 1) v
  have hw : AnalyticAt ℂ W (x:ℂ) := (analyticAt_const.add H).div (analyticAt_const.sub H) nd
  have hc : AnalyticAt ℂ (fun z ↦ conj (W (conj z))) (x:ℂ) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have t : Tendsto (conj : ℂ→ℂ) (𝓝 (x:ℂ)) (𝓝 (x:ℂ)) := by simpa using (Complex.continuous_conj.tendsto (x:ℂ))
    filter_upwards [t (Complex.analyticAt_iff_eventually_differentiableAt.mp hw)] with z hz
    exact differentiableAt_conj_conj_iff.mpr hz
  change ∀ᶠ z : ℂ in 𝓝 (x:ℂ), W z = conj (W (conj z))+c
  apply (hw.frequently_eq_iff_eventually_eq (hc.add (analyticAt_const (v:=c)))).mp
  have ti : Tendsto (fun b : ℝ ↦ (b:ℂ)) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,
      Filter.mem_of_superset self_mem_nhdsWithin fun _ ne ↦ fun eqn ↦ ne (Complex.ofReal_inj.mp eqn)⟩
  intro bad
  have bad' : ∀ᶠ b : ℝ in 𝓝[≠] x, ¬(W (b:ℂ) = conj (W (conj (b:ℂ)))+c) := ti bad
  obtain ⟨b,ne,pos⟩ := (bad'.and (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx))).exists
  apply ne
  rw [Complex.conj_ofReal]
  have v := thirdEdge_cayley h (inv_pos.mpr (zero_lt_one.trans pos)) (inv_lt_one_of_one_lt₀ pos)
  rw [←bankChart_real pos] at v
  change W (b:ℂ) = _ at v
  rw [v]
  simp only [c,q,map_add,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

end OggCES.CDT.Schwarz
