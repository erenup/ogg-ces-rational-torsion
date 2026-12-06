module
public import OggCES.CDTPuncturedMean
public import OggCES.CDTLambdaDiscLift
public import OggCES.CDTHolonomyFieldDegree
public import OggCES.CDTSchwarzGamma
public import OggCES.CuspBranchAtWidth

/-! The integral λ/16 parameter on two disks and its boundary mean. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open J0 J0.CDTLambdaCoordinate Metric Set Filter Function Complex PowerSeries
open Real
open scoped Topology

def shrinkRadius (N : ℕ) : ℝ := 1-((N:ℝ)⁻¹)^3/4

theorem shrinkRadius_mem {N : ℕ} (hn : 0<N) :
    0 < shrinkRadius N ∧ shrinkRadius N < 1 := by
  have one : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le one
  have small : ((N:ℝ)⁻¹)^3 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr pos.le) ((inv_le_one₀ pos).mpr one)
  have nz : 0 < ((N:ℝ)⁻¹)^3 := by positivity
  unfold shrinkRadius
  constructor <;> linarith

def rootSixteen (N : ℕ) : ℝ := (16:ℝ)^((N:ℝ)⁻¹)

theorem rootSixteen_one_le (N : ℕ) : 1 ≤ rootSixteen N :=
  Real.one_le_rpow (by norm_num) (by positivity)

def scaledChart (N : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  F ((shrinkRadius N:ℂ)*z) / (rootSixteen N:ℂ)

private theorem shrink_mem {N : ℕ} (hn : 0<N) {z : ℂ} (hz : z ∈ closedBall 0 1) :
    (shrinkRadius N:ℂ)*z ∈ ball 0 1 := by
  obtain ⟨pos,small⟩ := shrinkRadius_mem hn
  rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  exact (mul_le_of_le_one_right pos.le (mem_closedBall_zero_iff.mp hz)).trans_lt small

theorem scaledChart_analytic {N : ℕ} (hn : 0<N) {F : ℂ → ℂ}
    (h : AnalyticOnNhd ℂ F (ball 0 1)) :
    AnalyticOnNhd ℂ (scaledChart N F) (closedBall 0 1) := fun _ hz ↦
  ((h _ (shrink_mem hn hz)).comp (analyticAt_const.mul analyticAt_id)).div_const

private theorem proximity_scale_argument (F : ℂ → ℂ) (r : ℝ) :
    proximity 1 (fun z ↦ F ((r:ℂ)*z)) = proximity r F := by
  simp [proximity,circleAverage,circleMap]

theorem scaledChart_mean_le {N : ℕ} (hn : 0<N) {F : ℂ → ℂ}
    (h : AnalyticOnNhd ℂ F (ball 0 1)) :
    logarithmicMean ((scaledChart N F)^N) ≤ N*proximity (shrinkRadius N) F := by
  change proximity 1 ((scaledChart N F)^N) ≤ _
  rw [proximity_pow,← proximity_scale_argument F (shrinkRadius N)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have inc : sphere (0:ℂ) |(1:ℝ)| ⊆ closedBall 0 1 := by simpa using (sphere_subset_closedBall (x := (0:ℂ)) (ε := 1))
  have raw : ContinuousOn (fun z : ℂ ↦ F ((shrinkRadius N:ℂ)*z)) (sphere 0 |(1:ℝ)|) :=
    h.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
      (fun _ hz ↦ shrink_mem hn (inc hz))
  apply circleAverage_mono (proximity_integrable ((scaledChart_analytic hn h).continuousOn.mono inc))
    (proximity_integrable raw)
  intro z _
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left ..))
  apply max_le_max_left
  rw [scaledChart,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (zero_le_one.trans (rootSixteen_one_le N))]
  exact div_le_self (norm_nonneg _) (rootSixteen_one_le _)

/-- The mean on the outer circle at the CDT shrinking radius is O(log N),
with one absolute constant for all allowed disk maps and levels. -/
theorem scaledChart_mean_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (ball 0 1) → F 0 = 0 → (∀ z ∈ ball 0 1, deriv F z ≠ 0) →
      1 ≤ ‖deriv F 0‖ → (∀ z ∈ ball 0 1, F z^N ≠ 1) →
      logarithmicMean ((scaledChart N F)^N) ≤ C*(1+Real.log (4*(N:ℝ)^3)) := by
  obtain ⟨C,cp,H⟩ := punctured_disk_mean_growth
  refine ⟨C,cp,?_⟩
  intro N level F hol f0 et slope av
  have np : 0<N := by omega
  obtain ⟨pos,small⟩ := shrinkRadius_mem np
  have t := H N level F hol f0 et slope av _ pos.le small
  have eqn : (1-shrinkRadius N)⁻¹ = 4*(N:ℝ)^3 := by simp [shrinkRadius]
  rw [eqn] at t
  exact (scaledChart_mean_le np hol).trans t

/-- The substitution is the Taylor series of an analytic germ turning the
integral cusp parameter into the Nth power of the scaled disk map. -/
structure LambdaHolonomyChart (N : ℕ) (hn : 0<N) (F : ℂ → ℂ) where
  substitution : PowerSeries ℂ
  radius : ℝ
  cap : ℝ
  radius_pos : 0<radius
  radius_lt : radius < 1
  cap_ge : 1 ≤ cap
  discs : TwoDiscs (expand N hn.ne' forward) substitution radius 1 cap
  inner_eq : discs.inner = fun q ↦ coordinate (q^N)
  outer_eq : discs.outer = (scaledChart N F)^N
  germ : ℂ → ℂ
  germ_analytic : AnalyticAt ℂ germ 0
  germ_zero : germ 0 = 0
  germ_series : X * substitution = taylorAtZero germ
  parameter_germ : (fun z ↦ coordinate ((germ z)^N)) =ᶠ[𝓝 0] (scaledChart N F)^N
  slope : substitution.constantCoeff = deriv F 0 * shrinkRadius N / rootSixteen N

theorem exists_lambdaHolonomyChart {N : ℕ} (hn : 0<N) {F : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ F (ball 0 1)) (f0 : F 0=0) :
    Nonempty (LambdaHolonomyChart N hn F) := by
  obtain ⟨U,u0,au,du,root,_⟩ := normalized_disk_coordinate hn
  have au0 := au 0 (mem_ball_self one_pos)
  have nz : deriv U 0 ≠ 0 := du ▸ one_ne_zero
  let invU := au0.hasStrictDerivAt.localInverse _ _ _ nz
  have ai : AnalyticAt ℂ invU 0 := by simpa [invU,u0] using au0.analyticAt_localInverse nz
  have left : invU ∘ U =ᶠ[𝓝 0] id := au0.hasStrictDerivAt.eventually_left_inverse nz
  have i0 : invU 0=0 := by simpa [u0] using left.self_of_nhds
  have right : U ∘ invU =ᶠ[𝓝 0] id := by
    change ∀ᶠ z in 𝓝 (0:ℂ), U (invU z)=z
    simpa only [u0] using (HasStrictDerivAt.eventually_right_inverse (f := U) (a := 0) au0.hasStrictDerivAt nz)
  have di : deriv invU 0=1 := by
    have h := left.deriv_eq
    rw [deriv_comp 0 (by simpa [u0] using ai.differentiableAt) au0.differentiableAt,
      u0,du,mul_one,deriv_id] at h
    exact h
  let c := scaledChart N F
  have ac := scaledChart_analytic hn hol
  have ac0 : AnalyticAt ℂ c 0 := ac 0 (mem_closedBall_self zero_le_one)
  have c0 : c 0=0 := by simp [c,scaledChart,f0]
  let g := invU ∘ c
  have ag : AnalyticAt ℂ g 0 := (show AnalyticAt ℂ invU (c 0) by rwa [c0]).comp ac0
  have g0 : g 0=0 := by simp [g,c0,i0]
  let u := PowerSeries.mk (fun i ↦ (taylorAtZero g).coeff (i+1))
  have su : X*u = taylorAtZero g := by
    have s := eq_X_mul_shift_add_const (taylorAtZero g)
    simpa [u,← coeff_zero_eq_constantCoeff_apply,taylorAtZero,g0] using s.symm
  have dg : u.constantCoeff = deriv F 0 * shrinkRadius N / rootSixteen N := by
    have ider : DifferentiableAt ℂ invU (c 0) := by rw [c0]; exact ai.differentiableAt
    have df := (hol 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt
    have lin := (hasDerivAt_id (0:ℂ)).const_mul (shrinkRadius N:ℂ)
    have df' : HasDerivAt F (deriv F 0) ((shrinkRadius N:ℂ)*0) := by simpa using df
    have dc := ((df'.comp 0 lin).div_const (rootSixteen N:ℂ)).deriv
    change constantCoeff (mk _) = _
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_mk]
    simp only [zero_add,taylorAtZero,coeff_mk,Nat.factorial_one,Nat.cast_one,div_one,
      one_mul,iteratedDeriv_one,g,deriv_comp 0 ider ac0.differentiableAt,c0,di]
    change deriv (fun x : ℂ ↦ F ((shrinkRadius N:ℂ)*x)/(rootSixteen N:ℂ)) 0 = _
    simpa only [mul_one,Function.comp_def,id_eq] using dc
  let inner := fun q : ℂ ↦ coordinate (q^N)
  let outer := c^N
  have hi : inner = U^N := funext fun q ↦ (root q).symm
  have ain : AnalyticOnNhd ℂ inner (ball 0 1) := hi ▸ au.pow N
  have inner0 : inner 0=0 := by simp [inner,zero_pow hn.ne']
  have inSmall : ∀ᶠ z in 𝓝 0, inner z ∈ ball (0:ℂ) 1 := by
    have t := (ain 0 (mem_ball_self one_pos)).continuousAt.tendsto
    rw [inner0] at t
    exact t (ball_mem_nhds _ one_pos)
  obtain ⟨d,dp,small⟩ := (nhds_basis_closedBall.mem_iff).mp inSmall
  let r := min d (1/2)
  have rp : 0 < r := lt_min dp (by norm_num)
  have r1 : r < 1 := (min_le_right ..).trans_lt (by norm_num)
  have ao : AnalyticOnNhd ℂ outer (closedBall 0 1) := ac.pow N
  obtain ⟨w,_,bound⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ ao.continuousOn.norm
  have t : Tendsto c (𝓝 0) (𝓝 0) := by simpa only [c0] using ac0.continuousAt.tendsto
  have agree : inner ∘ g =ᶠ[𝓝 0] outer := by
    filter_upwards [t.eventually right] with z hz
    change U (invU (c z)) = c z at hz
    change coordinate ((invU (c z))^N) = c z ^ N
    rw [← root,hz]
  let par : TwoDiscs (expand N hn.ne' forward) u r 1 (max 1 ‖outer w‖) := {
    inner := inner
    outer := outer
    inner_regular := (ain.differentiableOn.mono (closedBall_subset_ball r1)).diffContOnCl_ball (by rfl)
    outer_regular := ao.differentiableOn.diffContOnCl_ball (by rfl)
    inner_series := by
      dsimp only [inner]
      rw [PadicDisc.taylor_at_power analytic_coordinate hn.ne',taylor_coordinate,map_expand]
    outer_series := by rw [su,← taylor_comp (ain 0 (mem_ball_self one_pos)) ag g0,taylorAtZero_congr agree]
    inner_norm := fun z hz ↦ (mem_ball_zero_iff.mp (small
      (closedBall_subset_closedBall (min_le_left ..) (sphere_subset_closedBall hz)))).le
    outer_norm := fun z hz ↦ (bound (sphere_subset_closedBall hz)).trans (le_max_right ..) }
  exact ⟨⟨u,r,_,rp,r1,le_max_left ..,par,rfl,rfl,g,ag,g0,su,agree,dg⟩⟩

end OggCES.CDT
