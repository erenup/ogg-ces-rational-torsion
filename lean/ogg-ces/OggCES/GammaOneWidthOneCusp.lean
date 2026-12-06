import OggCES.GammaOneTowerField
import Theorems.Thm_ModularCurve_mem_qExpFunctionFieldC_rat_iff_mem_intFormRatiosC

/-! # The width-one meromorphic parameter of a rational function on X₁(N) -/

noncomputable section

namespace OggCES.J1.Fourier

open OggCES.J0 ModularCurve CongruenceSubgroup CongruenceFourier LaurentEvaluation
open UpperHalfPlane ModularForm Function Filter
open scoped Topology MatrixGroups

private theorem integral_cusp_eval {Γ : Subgroup SL(2,ℤ)} {k : ℤ}
    (per : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods) (f : ModularForm Γ k)
    {a : PowerSeries ℤ} (integral : IsIntegralQExp f a) :
    CuspEval (intSeriesC ℂ a) (cuspFunction 1 f) := by
  let : Fact (IsCusp .infty (Γ : Subgroup (GL (Fin 2) ℝ))) := ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos per⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q nq sq
  have sums := UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f per) (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f) (mem_ball_zero_iff.mp sq)
  rw [← integral] at sums
  simp only [smul_eq_mul] at sums
  simpa only [PadicDisc.pack, HahnSeries.single_zero_one, one_mul, zpow_zero, intSeriesC]
    using PadicDisc.pack_eval (b := 0) (show q ≠ 0 from nq) sums

/-- The same representative gives the actual element of the congruence tower and the
meromorphic width-one germ evaluated by its original integral Fourier fraction. -/
theorem width_one_model (N : ℕ) [NeZero N] (x : x1FunctionField N) :
    ∃ (i : TowerGenerator) (Y : ℂ → ℂ), i.value = (towerEmbedding N x).val ∧
      MeromorphicAt Y 0 ∧ (∀ z : ℍ, i.f z = Y (Periodic.qParam 1 z)) ∧
      CuspEval (JFourier.asLaurent ℂ (fraction N x)) Y := by
  have per : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]
    exact AddSubgroup.mem_zmultiples 1
  obtain ⟨k,A,B,a,b,ha,hb,_,eqn⟩ :=
    (mem_qExpFunctionFieldC_rat_iff_mem_intFormRatiosC (Gamma1 N) per x.val).mp x.property
  obtain ⟨i, hi, value⟩ := ratio_generator A B ha hb
  let Y := cuspFunction 1 A / cuspFunction 1 B
  have am := (ModularFormClass.analyticAt_cuspFunction_zero A one_pos per).meromorphicAt
  have bm := (ModularFormClass.analyticAt_cuspFunction_zero B one_pos per).meromorphicAt
  refine ⟨i,Y,Subtype.ext (value.trans (by rw [towerEmbedding_val,eqn])), am.div bm, ?_, ?_⟩
  · intro z
    rw [hi]
    exact congrArg₂ (· / ·) (SlashInvariantFormClass.eq_cuspFunction A z per one_ne_zero).symm
      (SlashInvariantFormClass.eq_cuspFunction B z per one_ne_zero).symm
  · have form : JFourier.asLaurent ℂ (fraction N x) =
        intSeriesC ℂ a / intSeriesC ℂ b := by
      rw [← FourierBaseChange.coefficients_asLaurent, fraction_spec, eqn, map_div₀,
        coefficients_integral_series, coefficients_integral_series]
    rw [form]
    have inv := eval_inv bm (integral_cusp_eval per B hb)
    filter_upwards [integral_cusp_eval per A ha, inv, self_mem_nhdsWithin] with q aa bb nq
    simpa only [Y, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using aa.mul (show q ≠ 0 from nq) bb

end OggCES.J1.Fourier

