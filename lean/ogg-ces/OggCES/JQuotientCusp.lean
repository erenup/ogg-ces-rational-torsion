import OggCES.ComplexPlanePoints
import OggCES.JRamification

/-! Properness at the cusp and the single orbit above large j-values. -/

section
noncomputable section
namespace OggCES.J0.JUniformization
open Complex UpperHalfPlane ModularGroup Set Filter Function
open scoped MatrixGroups Topology Modular

theorem norm_large (B : ℝ) : ∃ Y : ℝ, ∀ z : ℍ, Y≤z.im → B<‖analyticJ z‖ := by
  let q : ℍ → ℂ := fun z ↦ Periodic.qParam 1 z
  have tq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have tu : Tendsto (fun z ↦ ‖analyticJUnit (q z)‖) atImInfty (𝓝 1) := by
    simpa using (analyticJUnit_analytic.continuousAt.tendsto.comp tq).norm
  have m : 0 < max B 1 := zero_lt_one.trans_le (le_max_right ..)
  apply (atImInfty_mem {z : ℍ | B<‖analyticJ z‖}).mp
  filter_upwards [tu.eventually_const_lt (show (1:ℝ)/2<1 by norm_num),
    (tq.norm).eventually_lt_const (show ‖(0:ℂ)‖<1/(2*max B 1) by rw [norm_zero]; positivity)] with z ju small
  rw [analyticJ_eq_unit_div_q,norm_div]
  have nq : 0<‖q z‖ := norm_pos_iff.mpr (Periodic.qParam_ne_zero _)
  apply (lt_div_iff₀ nq).mpr
  have e := (lt_div_iff₀ (by positivity : 0<2*max B 1)).mp small
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left B 1) nq.le]

private theorem equal_parameter {z w : ℍ} (h : Periodic.qParam 1 (w:ℂ)=Periodic.qParam 1 (z:ℂ)) :
    ∃ g : SL(2,ℤ), g • z=w := by
  obtain ⟨k,e⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  let a : ℂ := 2*(Real.pi:ℂ)*Complex.I
  have na : a≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have eq : (w:ℂ)=(k:ℂ)+(z:ℂ) := by
    apply mul_left_cancel₀ na
    change a*(w:ℂ)/((1:ℝ):ℂ) = a*(z:ℂ)/((1:ℝ):ℂ)+(k:ℂ)*a at e
    simp only [ofReal_one,div_one] at e
    linear_combination e
  refine ⟨T^k,UpperHalfPlane.ext ?_⟩
  rw [modular_T_zpow_smul,coe_vadd]
  simpa only [ofReal_intCast] using eq.symm

theorem high_orbits : ∃ Y : ℝ, ∀ z w : ℍ, Y≤z.im → Y≤w.im → analyticJ z=analyticJ w →
    ∃ g : SL(2,ℤ), g • z=w := by
  let v := fun q : ℂ ↦ q/analyticJUnit q
  have df : HasStrictDerivAt v 1 0 := by
    change HasStrictDerivAt (id/analyticJUnit) 1 0
    simpa using! (hasStrictDerivAt_id (𝕜:=ℂ) (0:ℂ)).div analyticJUnit_analytic.hasStrictDerivAt (by simp)
  let G := df.localInverse _ _ _ one_ne_zero
  have inv : ∀ᶠ q in 𝓝 (0:ℂ), G (v q)=q := df.eventually_left_inverse one_ne_zero
  have tq : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 z) atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  obtain ⟨Y,near⟩ := (atImInfty_mem _).mp (tq.eventually inv)
  refine ⟨Y,fun z w hz hw eqn ↦ equal_parameter ?_⟩
  have reciprocal (t : ℍ) : v (Periodic.qParam 1 t)=(analyticJ t)⁻¹ := by
    rw [analyticJ_eq_unit_div_q,inv_div]
  have wz : v (Periodic.qParam 1 w)=v (Periodic.qParam 1 z) := by rw [reciprocal,reciprocal,eqn]
  exact (near w hw).symm.trans ((congrArg G wz).trans (near z hz))

theorem single_orbit_at_infinity :
    ∃ B : ℝ, ∀ z w : ℍ, B<‖analyticJ z‖ → analyticJ z=analyticJ w → ∃ g : SL(2,ℤ), g • z=w := by
  obtain ⟨Y,unique⟩ := high_orbits
  obtain ⟨B,bound⟩ := (isCompact_truncatedFundamentalDomain Y).bddAbove_image
    analyticJ_holomorphic.continuous.norm.continuousOn
  refine ⟨B,fun z w big eqn ↦ ?_⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd z
  obtain ⟨h,hh⟩ := exists_smul_mem_fd w
  have height (t : ℍ) (rep : SL(2,ℤ)) (mem : rep • t ∈ 𝒟) (large : B<‖analyticJ t‖) :
      Y≤(rep • t).im := by
    by_contra! below
    have val := bound ⟨rep • t,show rep • t ∈ truncatedFundamentalDomain Y from ⟨mem,below.le⟩,rfl⟩
    exact (not_lt_of_ge (analyticJ_invariant rep t ▸ val)) large
  obtain ⟨k,e⟩ := unique (g • z) (h • w) (height z g hg big) (height w h hh (eqn ▸ big))
    (by simpa only [analyticJ_invariant] using eqn)
  exact ⟨h⁻¹*(k*g),by rw [mul_smul,mul_smul,e,inv_smul_smul]⟩

end OggCES.J0.JUniformization
