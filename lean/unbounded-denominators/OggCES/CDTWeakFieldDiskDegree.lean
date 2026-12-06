module
public import OggCES.CDTClearedFourier
public import OggCES.CDTWeakFieldMean

/-! The absolute degree bound for the actual bounded-denominator weak
modular field, including analytic continuation of its generators. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CDTLambdaCoordinate J0.TraceCongruence J0.CongruenceFourier Metric
  UpperHalfPlane ModularForm Filter Function PowerSeries
open scoped MatrixGroups Topology Manifold

private theorem boundary_bound {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (h : DiffContOnCl ℂ f (ball 0 r)) : ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ sphere 0 r, ‖f z‖ ≤ B := by
  obtain ⟨w,_,maximal⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn
    ⟨0,mem_closedBall_self hr.le⟩ h.continuousOn_ball.norm
  exact ⟨max 1 ‖f w‖,le_max_left ..,fun _ hz ↦ (maximal (sphere_subset_closedBall hz)).trans (le_max_right ..)⟩

/-- Every specified integral clearing of a bounded Fourier generator
extends on both disks after multiplying by another power of λ/16. -/
theorem continuationAt_of_disk {N : ℕ} (hn : 0<N) {F : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ F (ball 0 1)) (av : ∀ z ∈ ball 0 1, F z^N ≠ 1)
    (a : LambdaHolonomyChart N hn F) : ContinuationAt hn a.substitution a.radius := by
  classical
  intro x hx d k A eqA
  obtain ⟨Γ,fi,width,w,wp,f,good,h,d₀,b,S,⟨c,level⟩,sums,hx⟩ := hx
  let pos := Nat.mul_pos (by decide : 0<2) hn
  have hc : 0<c := Nat.pos_of_mul_pos_left (level ▸ pos)
  obtain ⟨K,lift⟩ := clearedCusp_continues hn width wp good hol av a
  let t := K+c*(-b).toNat
  let l := t+k
  have hk : K≤l := by dsimp [l,t]; omega
  have le1 : c*(-b).toNat ≤ l := by dsimp [l,t]; omega
  have le2 := le1.trans (Nat.le_mul_of_pos_left l hn)
  let j : ℤ := (N:ℤ)*l+c*b
  have nonneg : 0≤j := by
    have h₁ : (c:ℤ)*(-b).toNat ≤ (N:ℤ)*l := by exact_mod_cast le2
    have h₂ := mul_le_mul_of_nonneg_left (Int.self_le_toNat (-b)) (Int.natCast_nonneg c)
    dsimp [j]; linarith
  let i₀ : SL(2,ℤ) ⧸ Γ := QuotientGroup.mk 1
  obtain ⟨ain,H,aout,eqn⟩ := lift l hk i₀
  let G (q : ℂ) := ((d:ℕ):ℂ)*clearedCusp N l f i₀ q
  let B (z : ℂ) := ((d:ℕ):ℂ)*H z
  have ag : AnalyticOnNhd ℂ G (ball 0 1) := fun z hz ↦ analyticAt_const.mul (ain z hz)
  have ib : DiffContOnCl ℂ G (ball 0 a.radius) := ag.differentiableOn.diffContOnCl_ball
    (closedBall_subset_ball a.radius_lt)
  have ob : DiffContOnCl ℂ B (ball 0 1) := ⟨(differentiableOn_const ((d:ℕ):ℂ)).mul aout.differentiableOn,
    continuousOn_const.mul aout.continuousOn⟩
  obtain ⟨B₁,b₁,small⟩ := boundary_bound a.radius_pos ib
  obtain ⟨B₂,b₂,large⟩ := boundary_bound one_pos ob
  refine ⟨t,B₁,B₂,b₁,b₂,⟨⟨G,B,?_,?_,ib,ob,small,large⟩⟩⟩
  · apply series_injective pos
    change seriesEmbedding pos ((expand N hn.ne' forward)^t*A) = seriesAt pos (taylorAtZero G)
    have formal := embedded_cleared_series hn h.property hc level width good.2.1 d₀ d sums
      (Int.toNat_of_nonneg nonneg) (ain 0 (mem_ball_self one_pos))
    change seriesAt pos (taylorAtZero G) = _ at formal
    rw [← hx] at formal
    rw [formal,map_mul,map_pow,coordinate_at_width hn,eqA,show l=t+k from rfl,pow_add]
    ring
  · rw [a.germ_series,← taylor_comp (ag 0 (mem_ball_self one_pos)) a.germ_analytic a.germ_zero]
    exact taylorAtZero_congr (eqn.symm.mono fun z ez ↦ congrArg (fun v : ℂ ↦ ((d:ℕ):ℂ)*v) ez)

/-- The analytic upper bound for the actual fields R(2N). Only the disk
map itself and its geometric properties are needed. -/
theorem weak_degree_of_disk :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (ball 0 1) → F 0=0 → (∀ z ∈ ball 0 1, deriv F z ≠ 0) →
      Schwarz.scale N ≤ ‖deriv F 0‖ → (∀ z ∈ ball 0 1, F z^N ≠ 1) →
      FiniteDimensional base (R N) ∧
        (Module.finrank base (R N):ℝ) ≤ C*(N:ℝ)^3*(1+Real.log (4*(N:ℝ)^3)) := by
  obtain ⟨C,cp,H⟩ := absolute_degree_of_disk_continuation
  refine ⟨C,cp,?_⟩
  intro N level F hol f0 et gain av
  have hn : 0<N := by omega
  obtain ⟨a⟩ := exists_lambdaHolonomyChart hn hol f0
  exact H N level F hol f0 et gain av a (continuationAt_of_disk hn hol av a)

end OggCES.CDT.WeakFields
