module
public import OggCES.CDTLambdaUnramified
public import OggCES.MeromorphicRoots

/-! A holomorphic map from the full unit disk to the plane punctured at
the Nth roots of unity, obtained by taking the Nth root of λ(q^N). -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CDTLambdaCoordinate
open Set Filter Metric UpperHalfPlane Function
open scoped Topology Manifold MatrixGroups

local notation "D" => ball (0:ℂ) 1

/-- Continuation of the modular lambda function to the filled parameter disk. -/
def lambdaDisc (q : ℂ) : ℂ := 16*coordinate q

@[simp] theorem lambdaDisc_zero : lambdaDisc 0=0 := by simp [lambdaDisc]

theorem lambdaDisc_qParam (z : ℍ) : lambdaDisc (Periodic.qParam 2 z) = lambda z := by
  rw [lambdaDisc,← lambda_qParam]
  ring

private def unit (q : ℂ) : ℂ := 16*etaUnitAtZero 4 exponents q

private theorem unit_nz (q : ℂ) (hq : q ∈ D) : unit q ≠ 0 := by
  apply mul_ne_zero (by norm_num)
  apply Finset.prod_ne_zero_iff.mpr
  intro d hd
  apply zpow_ne_zero
  exact euler_ne (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) (Nat.pos_of_mem_divisors hd).ne')

private theorem unit_analytic : AnalyticOnNhd ℂ unit D := by
  intro z hz
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro d hd
  have mem : z^d ∈ D := mem_ball_zero_iff.mpr (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) (Nat.pos_of_mem_divisors hd).ne')
  have an : AnalyticAt ℂ eulerUnit (z^d) := ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt (isOpen_ball.mem_nhds mem)
  exact (an.comp (f:=fun z : ℂ ↦ z^d) (analyticAt_id.pow d)).fun_zpow (euler_ne (mem_ball_zero_iff.mp mem))

private theorem lambdaDisc_eq (q : ℂ) : lambdaDisc q = q*unit q := by unfold lambdaDisc coordinate unit; ring

theorem lambdaDisc_analytic : AnalyticOnNhd ℂ lambdaDisc D := fun q hq ↦ by
  rw [funext lambdaDisc_eq]
  exact analyticAt_id.mul (unit_analytic q hq)

private theorem point_of_parameter {q : ℂ} (hq : q∈D) (nq : q≠0) :
    ∃ z : ℍ, Periodic.qParam 2 z=q := by
  have h := Periodic.im_invQParam_pos_of_norm_lt_one (h:=(2:ℝ)) (by norm_num) (mem_ball_zero_iff.mp hq) nq
  exact ⟨⟨Periodic.invQParam 2 q,h⟩,Periodic.qParam_right_inv (by norm_num) nq⟩

theorem lambdaDisc_omit {q : ℂ} (hq : q ∈ D) : lambdaDisc q ≠ 1 := by
  by_cases e : q=0
  · simp [e]
  obtain ⟨z,rfl⟩ := point_of_parameter hq e
  rw [lambdaDisc_qParam]
  exact lambda_ne_one z

theorem lambdaDisc_unramified {q : ℂ} (hq : q ∈ D) : deriv lambdaDisc q ≠ 0 := by
  by_cases e : q=0
  · subst q
    have der := ((hasDerivAt_id (0:ℂ)).mul (unit_analytic 0 hq).differentiableAt.hasDerivAt).deriv
    change deriv (fun z : ℂ ↦ z*unit z) 0 = _ at der
    rw [funext lambdaDisc_eq,der]
    norm_num [unit]
  obtain ⟨z,rfl⟩ := point_of_parameter hq e
  have eqn : (lambdaDisc ∘ Periodic.qParam 2) =ᶠ[𝓝 (z:ℂ)] (lambda ∘ ofComplex) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with t ht
    simpa [Function.comp_def,ofComplex_apply_of_im_pos ht] using lambdaDisc_qParam ⟨t,ht⟩
  have nd := deriv_lambda_ne_zero z
  rw [← eqn.deriv_eq,deriv_comp _ (lambdaDisc_analytic _ hq).differentiableAt (Periodic.differentiable_qParam _)] at nd
  exact left_ne_zero_of_mul nd

/-- A full disk map unramified everywhere, including at the filled cusp.
Its conformal derivative has modulus 16^(1/N). -/
theorem exists_unramified_disk_lift {N : ℕ} (hN : 0<N) : ∃ F : ℂ → ℂ,
    F 0=0 ∧ AnalyticOnNhd ℂ F (ball 0 1) ∧
    (∀ q, F q ^ N = lambdaDisc (q^N)) ∧
    (∀ q ∈ ball 0 1, F q^N ≠ 1 ∧ deriv F q ≠ 0) ∧
    ‖deriv F 0‖ = (16:ℝ)^((N:ℝ)⁻¹) ∧
    F '' ball 0 1 = {t : ℂ | t^N ≠ 1} ∧
    (∀ ζ q : ℂ, ζ^N=1 → F (ζ*q) = ζ*F q) ∧
    (∀ q ∈ ball 0 1, F q = 0 ↔ q=0) ∧ (deriv F 0)^N=16 := by
  let _ : ContractibleSpace D := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,mem_ball_self one_pos⟩
  have sc : IsSimplyConnected D := inferInstanceAs (SimplyConnectedSpace D)
  obtain ⟨R,ar,eqn⟩ := exists_analytic_root_on sc isOpen_ball unit_analytic unit_nz hN
  have inside {q : ℂ} (hq : q∈D) : q^N ∈ D := mem_ball_zero_iff.mpr (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) hN.ne')
  let F := fun q : ℂ ↦ q*R (q^N)
  have ar' {q : ℂ} (hq : q ∈ D) : AnalyticAt ℂ (fun z : ℂ ↦ R (z^N)) q :=
    (ar _ (inside hq)).comp (f:=fun z : ℂ ↦ z^N) (analyticAt_id.pow N)
  have aF : AnalyticOnNhd ℂ F D := fun _ hq ↦ analyticAt_id.mul (ar' hq)
  have powF (q : ℂ) : F q ^ N = lambdaDisc (q^N) := by
    rw [lambdaDisc_eq,← eqn,mul_pow]
  have d0 : deriv F 0 = R 0 := by
    change deriv (id*(fun z : ℂ ↦ R (z^N))) 0 = _
    simpa [hN.ne'] using ((hasDerivAt_id (0:ℂ)).mul (ar' (mem_ball_self one_pos)).differentiableAt.hasDerivAt).deriv
  have scale : ‖R 0‖^N = (16:ℝ) := by
    simpa [norm_pow,unit] using congrArg norm (eqn 0)
  refine ⟨F,by simp [F],aF,powF,fun q hq ↦ ⟨powF q ▸ lambdaDisc_omit (inside hq),?_⟩,?_,?_,?_,?_,?_⟩
  · by_cases e : q=0
    · subst q
      rw [d0]
      intro nr
      simp [nr,hN.ne'] at scale
    have derivEq := congrArg (fun f : ℂ → ℂ ↦ deriv f q) (funext powF)
    change deriv (F^N) q = deriv (lambdaDisc ∘ fun z : ℂ ↦ z^N) q at derivEq
    rw [deriv_pow (aF q hq).differentiableAt,
      deriv_comp (h:=fun z : ℂ ↦ z^N) q (lambdaDisc_analytic _ (inside hq)).differentiableAt ((hasDerivAt_pow N q).differentiableAt),
      deriv_pow_field] at derivEq
    intro d
    rw [d,mul_zero] at derivEq
    exact (mul_ne_zero (lambdaDisc_unramified (inside hq)) (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ e))) derivEq.symm
  · rw [d0,←scale,← Real.rpow_natCast (‖R 0‖),← Real.rpow_mul (norm_nonneg _),mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'),Real.rpow_one]
  · ext t
    constructor
    · rintro ⟨q,hq,rfl⟩
      change F q^N ≠ 1
      rw [powF]; exact lambdaDisc_omit (inside hq)
    · intro ht
      by_cases nz : t=0
      · exact ⟨0,mem_ball_self one_pos,by simp [F,nz]⟩
      have mem : t^N ∈ Set.range lambda := by rw [range_lambda]; exact ⟨pow_ne_zero _ nz,ht⟩
      obtain ⟨z,hz⟩ := mem
      let q := Periodic.qParam 2 (z:ℂ)
      have hq : q∈D := mem_ball_zero_iff.mpr (by simpa [q] using norm_qParam_lt_one 2 z)
      have rne : R q ≠ 0 := by intro h; exact unit_nz _ hq (by rw [← eqn q,h,zero_pow hN.ne'])
      have prod : q*R q^N = t^N := by rw [eqn,← lambdaDisc_eq,lambdaDisc_qParam]; exact hz
      have pw : (t/R q)^N = q := by rw [div_pow,←prod,mul_div_cancel_right₀ _ (pow_ne_zero N rne)]
      refine ⟨t/R q,mem_ball_zero_iff.mpr ?_,?_⟩
      · apply lt_of_pow_lt_pow_left₀ N zero_le_one
        rw [← norm_pow,pw,one_pow]
        exact mem_ball_zero_iff.mp hq
      · simp [F,pw,rne]
  · intro ζ q e
    simp [F,mul_pow,e,mul_assoc]
  · intro q hq
    have nonzero : R (q^N) ≠ 0 := by
      intro zero
      exact unit_nz _ (inside hq) (by rw [← eqn,zero,zero_pow hN.ne'])
    simp [F,nonzero]
  · rw [d0,eqn 0]
    simp [unit]

/-- The global cusp chart with unit slope. Its Nth power is the actual
width-two parameter λ(q^N)/16 throughout the disk. -/
theorem normalized_disk_coordinate {N : ℕ} (hN : 0<N) : ∃ U : ℂ → ℂ,
    U 0=0 ∧ AnalyticOnNhd ℂ U (ball 0 1) ∧ deriv U 0=1 ∧
    (∀ q, U q^N=coordinate (q^N)) ∧ (∀ q∈ball 0 1, deriv U q ≠ 0) ∧
    (∀ q∈ball 0 1, U q=0 ↔ q=0) ∧ (∀ q∈ball 0 1, 16*U q^N ≠ 1) := by
  obtain ⟨F,f0,af,pw,good,_,_,_,zeros,slope⟩ := exists_unramified_disk_lift hN
  let a := deriv F 0
  have na : a≠0 := (good 0 (mem_ball_self one_pos)).2
  let U := fun q : ℂ ↦ F q/a
  have der (q : ℂ) : deriv U q = deriv F q/a := deriv_div_const _
  have up (q : ℂ) : U q^N = coordinate (q^N) := by
    change (F q/a)^N=_
    rw [div_pow,pw,slope,lambdaDisc]
    ring
  refine ⟨U,by simp [U,f0],fun q hq ↦ (af q hq).div analyticAt_const na,?_,up,?_,?_,?_⟩
  · exact (der 0).trans (div_self na)
  · intro q hq
    rw [der]
    exact div_ne_zero (good q hq).2 na
  · intro q hq
    simp [U,div_eq_zero_iff,na,zeros q hq]
  · intro q hq
    rw [up]
    change lambdaDisc (q^N) ≠ 1
    rw [← pw]
    exact (good q hq).1
end OggCES.J0.CDTLambdaCoordinate
