module
public import OggCES.CDTWeakBranchContinuation

/-! Continuation of cleared weak modular functions along a disk map
omitting the Nth roots of unity. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open J0 J0.CDTLambdaCoordinate J0.TraceCongruence J0.AnalyticRootJets WeakOrbit Metric
  UpperHalfPlane ModularForm Filter Function Polynomial Set
open scoped MatrixGroups Topology Manifold Polynomial

theorem rootSixteen_pow {N : ℕ} (hn : 0<N) : rootSixteen N ^ N = 16 := by
  rw [rootSixteen,← Real.rpow_mul_natCast (by norm_num),inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),Real.rpow_one]

/-- After clearing all cusp poles by a common power of λ/16, every branch
extends across the complete outer disk, with its chosen Fourier germ. -/
theorem clearedCusp_continues {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex]
    {N : ℕ} (hn : 0<N) (width : cuspWidth Γ ∣ 2*N)
    {w : SL(2,ℤ) → ℕ} (wp : ∀ g, 0<w g) {f : ℍ → ℂ} (good : f ∈ weakForms Γ 0 w)
    {F : ℂ → ℂ} (hol : AnalyticOnNhd ℂ F (ball 0 1))
    (av : ∀ z ∈ ball 0 1, F z^N ≠ 1) (a : LambdaHolonomyChart N hn F) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ i : SL(2,ℤ) ⧸ Γ,
      AnalyticOnNhd ℂ (clearedCusp N k f i) (ball 0 1) ∧
      ∃ H : ℂ → ℂ, DiffContOnCl ℂ H (ball 0 1) ∧ H =ᶠ[𝓝 0] clearedCusp N k f i ∘ a.germ := by
  classical
  let := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  obtain ⟨P,_,fac⟩ := analytic_orbit_equation wp good
  obtain ⟨K,clear⟩ := clearedCusp_analytic hn width wp good
  refine ⟨K,fun k hk i ↦ ⟨(clear k hk i).1,?_⟩⟩
  have branches := branches_at_filled_cusp good.1 good.2.1 fac hn width
    (fun j ↦ ⟨(clear k hk j).1 0 (mem_ball_self one_pos),(clear k hk j).2⟩)
  let ρ := shrinkRadius N
  have rp : 0<ρ := (shrinkRadius_mem hn).1
  have wide : 1 < ρ⁻¹ := (one_lt_inv₀ rp).mpr (shrinkRadius_mem hn).2
  let V := ball (0:ℂ) ρ⁻¹
  let s := scaledChart N F
  have inside {z : ℂ} (hz : z ∈ V) : (ρ:ℂ)*z ∈ ball 0 1 := by
    have lt := mem_ball_zero_iff.mp hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    simpa [rp.ne'] using (mul_lt_mul_of_pos_left lt rp)
  have hs : AnalyticOnNhd ℂ s V := fun _ hz ↦
    ((hol _ (inside hz)).comp (analyticAt_const.mul analyticAt_id)).div_const
  have maps : MapsTo s V {v | 16*v^N ≠ 1} := by
    intro z hz
    change 16*(F ((ρ:ℂ)*z)/(rootSixteen N:ℂ))^N ≠ 1
    rw [div_pow,← Complex.ofReal_pow,rootSixteen_pow hn]
    norm_num
    intro h
    apply av _ (inside hz)
    linear_combination h
  have v0 : (0:ℂ) ∈ V := mem_ball_self (zero_lt_one.trans wide)
  have base : AnalyticAt ℂ (clearedCusp N k f i ∘ a.germ) 0 :=
    (show AnalyticAt ℂ (clearedCusp N k f i) (a.germ 0) by rw [a.germ_zero]; exact (clear k hk i).1 0 (mem_ball_self one_pos)).comp a.germ_analytic
  have t : Tendsto a.germ (𝓝 0) (𝓝 0) := by simpa only [a.germ_zero] using a.germ_analytic.continuousAt.tendsto
  have valid : ∀ᶠ z in 𝓝 0, (clearedCusp N k f i ∘ a.germ) z ∈ branchValues N k P (s z) := by
    filter_upwards [t (ball_mem_nhds _ one_pos),a.parameter_germ] with z hz eqn
    rw [← cusp_parameter_values good.2.1 fac hn width (fun j ↦ (clear k hk j).2) hz eqn]
    exact mem_range_self i
  let _ : ContractibleSpace V := (convex_ball (0:ℂ) ρ⁻¹).contractibleSpace ⟨0,v0⟩
  obtain ⟨H,an,_,eqn⟩ := global_branch_on (U := V) isOpen_ball (show SimplyConnectedSpace V by infer_instance)
    (branches.pullback hs maps) v0 base valid
  exact ⟨H,an.differentiableOn.diffContOnCl_ball (closedBall_subset_ball wide),eqn⟩

end OggCES.CDT
