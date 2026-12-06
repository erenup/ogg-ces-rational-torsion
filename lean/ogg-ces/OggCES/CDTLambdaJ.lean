import OggCES.Compat.UpperHalfPlanePeriod

import OggCES.CDTLambdaModularity
import OggCES.JRamification
import OggCES.JLineFunctions

/-! # The simple pole of the Legendre invariant in the analytic lambda coordinate -/

section
noncomputable section

namespace OggCES.J0.CDTLambdaCoordinate

open UpperHalfPlane Function Filter ModularForm EisensteinSeries Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups Topology Manifold

/-- The j-invariant of the Legendre cubic with parameter t. -/
def legendreJ (t : ℂ) : ℂ := 256*(1-t+t^2)^3/(t^2*(1-t)^2)

theorem legendreJ_one_sub (t : ℂ) : legendreJ (1-t) = legendreJ t := by
  unfold legendreJ
  congr 1 <;> ring

theorem legendreJ_div_sub {t : ℂ} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    legendreJ (t/(t-1)) = legendreJ t := by
  have d : t-1 ≠ 0 := sub_ne_zero.mpr h1
  have e : 1-t ≠ 0 := sub_ne_zero.mpr h1.symm
  have a : 1-t/(t-1) ≠ 0 := by
    intro c
    field_simp [d] at c
    grind
  unfold legendreJ
  field_simp [h0,d,e,a]
  ring

/-- In the width-one coordinate the Legendre expression has a simple pole
with leading coefficient one. -/
theorem legendreJ_pole :
    Tendsto (fun z : ℍ ↦ Periodic.qParam 1 z * legendreJ (lambda z)) atImInfty (𝓝 1) := by
  let U := etaUnitAtZero 4 exponents
  let q := fun z : ℍ ↦ Periodic.qParam 2 z
  have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty (by norm_num)
  have hu : Tendsto (fun z ↦ U (q z)) atImInfty (𝓝 1) := by
    simpa [U, Function.comp_def] using (analyticAt_etaUnitAtZero 4 exponents).continuousAt.tendsto.comp hq
  have l (z : ℍ) : lambda z = 16 * q z * U (q z) := by
    have e := lambda_qParam z
    unfold coordinate at e
    dsimp [q,U]
    linear_combination 16*e
  have hl : Tendsto lambda atImInfty (𝓝 0) := by
    simpa only [← l, mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := (16:ℂ))).mul hq).mul hu
  have lim := ((((tendsto_const_nhds (x := (1:ℂ))).sub hl).add (hl.pow 2)).pow 3).div
    ((hu.pow 2).mul (((tendsto_const_nhds (x := (1:ℂ))).sub hl).pow 2)) (by norm_num)
  apply (show Tendsto _ _ (𝓝 (1:ℂ)) by simpa using lim).congr'
  filter_upwards [hu.eventually_ne (by norm_num : (1:ℂ) ≠ 0),
    hl.eventually_ne (by norm_num : (0:ℂ) ≠ 1)] with z u0 l1
  have sq : q z ^ 2 = Periodic.qParam 1 z := by
    unfold q Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [Pi.div_apply]
  rw [← sq,legendreJ]
  have q0 : q z ≠ 0 := Periodic.qParam_ne_zero _
  have l0 : lambda z ≠ 0 := by rw [l]; exact mul_ne_zero (mul_ne_zero (by norm_num) q0) u0
  field_simp [u0, l0, q0, sub_ne_zero.mpr l1.symm]
  rw [l]
  ring

theorem S_fixed_I : S • (UpperHalfPlane.I : ℍ) = UpperHalfPlane.I := by
  rw [modular_S_smul]
  apply UpperHalfPlane.ext
  simp [Complex.inv_I]

theorem analyticJ_at_I : analyticJ UpperHalfPlane.I = 1728 := by
  let z := UpperHalfPlane.I
  have h := (ModularForm.slash_action_eq'_iff _ _ _ _).mp
    (congrFun (E₆.slash_action_eq' _ ⟨S,rfl⟩) z)
  change E₆ (S • UpperHalfPlane.I) = ((S 1 0 : ℂ) * (z:ℂ) + S 1 1) ^ (6:ℤ) * E₆ z at h
  rw [S_fixed_I] at h
  have m : ((S 1 0 : ℂ) * (z:ℂ) + S 1 1) ^ (6:ℤ) = -1 := by
    norm_num [S,z,coe_I,Complex.I_sq,pow_succ]
  rw [m] at h
  have e : E₆ z = 0 := by linear_combination h/2
  have d := discriminant_eq_E₄_cube_sub_E₆_sq z
  rw [analyticJ]
  apply (div_eq_iff (discriminant_ne_zero _)).2
  rw [e] at d
  linear_combination -1728*d

/-- An invariant holomorphic function with vanishing principal part at the
single cusp of the full modular group is constant. -/
theorem constant_of_subsimple_pole {F : ℍ → ℂ} (hol : MDiff F)
    (inv : ∀ (g : SL(2,ℤ)) z, F (g • z) = F z)
    (limit : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 z * F z) atImInfty (𝓝 0)) :
    ∃ c : ℂ, F = Function.const ℍ c := by
  let G := fun z : ℍ ↦ Periodic.qParam 1 z * F z
  have per : Periodic (G ∘ ofComplex) 1 := by
    apply OggCES.Compat.periodic_comp_ofComplex
    intro z
    change Periodic.qParam 1 _ * F _ = _
    rw [← modular_T_smul, inv, modular_T_smul]
    simp [G, Periodic.qParam, coe_vadd, mul_add, Complex.exp_add]
  have gh : MDiff G :=
    (Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).mul hol
  have gz : IsZeroAtImInfty G := limit
  have ha := analyticAt_cuspFunction_zero one_pos per gh gz.isBoundedAtImInfty
  have z0 := gz.cuspFunction_apply_zero one_pos
  have pos := (ha.analyticOrderAt_ne_zero).2 z0
  obtain ⟨V,hV,eqV⟩ := (natCast_le_analyticOrderAt ha (n := 1)).mp
    (Order.one_le_iff_ne_zero.mpr pos)
  have eq : cuspFunction 1 F =ᶠ[𝓝[≠] 0] V := by
    filter_upwards [nhdsWithin_le_nhds eqV,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with q h qnz qball
    have nq : q ≠ 0 := qnz
    have upper := Periodic.im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.mp qball) nq
    simp only [cuspFunction,Periodic.cuspFunction_eq_of_nonzero 1 _ nq,comp_apply,
      sub_zero,pow_one,G,ofComplex_apply_of_im_pos upper,coe_mk,
      Periodic.qParam_right_inv one_ne_zero nq] at h ⊢
    exact mul_left_cancel₀ nq h
  apply eq_const_of_nonnegative_cusp_orders (N := 1) one_pos hol (fun g _ ↦ inv g)
  intro g
  have same : cuspGerm 1 F g = cuspFunction 1 F := by
    change cuspFunction (gammaZeroCuspWidth 1 g) (fun z ↦ F (g • z)) = _
    rw [show (fun z ↦ F (g • z)) = F from funext (inv g)]
    simp [gammaZeroCuspWidth]
  rw [same]
  exact ⟨(MeromorphicAt.meromorphicAt_congr eq).mpr hV.meromorphicAt,
    meromorphicOrderAt_congr eq ▸ hV.meromorphicOrderAt_nonneg⟩

/-- The two generator formulas determine the Legendre expression globally. -/
theorem legendreJ_lambda (z : ℍ) : legendreJ (lambda z) = analyticJ z := by
  let f := fun w : ℍ ↦ legendreJ (lambda w)
  have hol : MDiff f := (mdifferentiable_const.mul
    (((mdifferentiable_const.sub holomorphic_lambda).add (holomorphic_lambda.pow 2)).pow 3)).div
    ((holomorphic_lambda.pow 2).mul ((mdifferentiable_const.sub holomorphic_lambda).pow 2))
    (fun w ↦ mul_ne_zero (pow_ne_zero _ (lambda_ne_zero w)) (pow_ne_zero _ (sub_ne_zero.mpr (lambda_ne_one w).symm)))
  have si : ∀ w : ℍ, f (S • w) = f w := fun w ↦ by simp only [f,lambda_S,legendreJ_one_sub]
  have ti : ∀ w : ℍ, f (T • w) = f w := fun w ↦ by
    simp only [f,lambda_T,legendreJ_div_sub (lambda_ne_zero w) (lambda_ne_one w)]
  have invariant (g : SL(2,ℤ)) (w : ℍ) : f (g • w) = f w := by
    have a := SlashInvariantForm.slash_action_generators_SL2Z (k := 0)
      (by simpa [SL_slash_def] using funext si) (by simpa [SL_slash_def] using funext ti) g
    simpa [SL_slash_def] using congrFun a w
  have jlim : Tendsto (fun w : ℍ ↦ Periodic.qParam 1 w * analyticJ w) atImInfty (𝓝 1) := by
    have h := analyticJUnit_analytic.continuousAt.tendsto.comp (qParam_tendsto_atImInfty (h := 1) one_pos)
    simpa only [analyticJ_eq_unit_div_q, ← mul_div_assoc, mul_div_cancel_left₀ _ (Periodic.qParam_ne_zero _), Function.comp_def, analyticJUnit_zero] using h
  have lim : Tendsto (fun w : ℍ ↦ Periodic.qParam 1 w * (f w - analyticJ w)) atImInfty (𝓝 0) := by
    simpa [f, mul_sub] using legendreJ_pole.sub jlim
  obtain ⟨c,hc⟩ := constant_of_subsimple_pole (hol.sub analyticJ_holomorphic)
    (fun g w ↦ congrArg₂ (· - ·) (invariant g w) (analyticJ_invariant g w)) lim
  have atI := lambda_S UpperHalfPlane.I
  rw [S_fixed_I] at atI
  have half : lambda UpperHalfPlane.I = 1/2 := by linear_combination atI / 2
  have ec := congrFun hc UpperHalfPlane.I
  change legendreJ (lambda UpperHalfPlane.I) - analyticJ UpperHalfPlane.I = c at ec
  rw [half,analyticJ_at_I] at ec
  norm_num [legendreJ] at ec
  have hz := congrFun hc z
  change legendreJ (lambda z) - analyticJ z = c at hz
  linear_combination hz - ec

/-- Each nonsingular Legendre parameter occurs on the actual upper half plane. -/
theorem range_lambda : Set.range lambda = {t : ℂ | t ≠ 0 ∧ t ≠ 1} := by
  ext t
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨lambda_ne_zero z,lambda_ne_one z⟩
  · intro ht
    obtain ⟨t0,t1⟩ := ht
    obtain ⟨z,hz⟩ := analyticJ_surjective (legendreJ t)
    let x := lambda z
    have x0 : x ≠ 0 := lambda_ne_zero z
    have x1 : x ≠ 1 := lambda_ne_one z
    have eq : legendreJ x = legendreJ t := (legendreJ_lambda z).trans hz
    unfold legendreJ at eq
    field_simp [t0,x0,sub_ne_zero.mpr t1.symm,sub_ne_zero.mpr x1.symm] at eq
    have split : (t-x) * (t-(1-x)) * ((x-1)*t-x) * ((1-x)*t-1) * (x*t-1) * (x*t-(x-1)) = 0 := by
      linear_combination eq
    simp only [mul_eq_zero,sub_eq_zero] at split
    rcases split with ((((e | e) | e) | e) | e) | e
    · exact ⟨z,e.symm⟩
    · exact ⟨S • z,(lambda_S z).trans e.symm⟩
    · refine ⟨T • z,?_⟩
      rw [lambda_T]
      exact (div_eq_iff (sub_ne_zero.mpr x1)).mpr (by simpa [mul_comm] using e.symm)
    · refine ⟨S • (T • z),?_⟩
      rw [lambda_S,lambda_T]
      change 1-x/(x-1) = t
      field_simp [sub_ne_zero.mpr x1]
      linear_combination e
    · refine ⟨S • (T • (S • z)),?_⟩
      rw [lambda_S,lambda_T,lambda_S]
      change 1-(1-x)/(1-x-1) = t
      rw [show 1-x-1 = -x by ring]
      field_simp [x0]
      linear_combination -e
    · refine ⟨T • (S • z),?_⟩
      rw [lambda_T,lambda_S]
      change (1-x)/(1-x-1) = t
      rw [show 1-x-1 = -x by ring]
      field_simp [x0]
      linear_combination -e

end OggCES.J0.CDTLambdaCoordinate
