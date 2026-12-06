import Definitions.Def_ModularCurve_X1
import OggCES.RationalUnitRepresentative
import OggCES.FourierTensorBaseChange
import OggCES.TowerAnalyticRepresentatives

/-! # Integral modular form ratios as elements of the congruence Fourier tower -/

noncomputable section
namespace OggCES.J1.Fourier

open OggCES.J0 ModularCurve CongruenceSubgroup CongruenceFourier LaurentEvaluation
open UpperHalfPlane ModularForm Filter Function TraceCongruence
open scoped Topology MatrixGroups

private theorem period_one (N : ℕ) :
    (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma1]
  exact AddSubgroup.mem_zmultiples 1

private theorem cusp_evaluation {N : ℕ} {k : ℤ} (f : ModularForm (Gamma1 N) k)
    {a : PowerSeries ℤ} (ha : IsIntegralQExp f a) :
    CuspEval (intSeriesC ℂ a) (cuspFunction 1 f) := by
  have hp := period_one N
  let : Fact (IsCusp .infty (Gamma1 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hp⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hsmall
  have sums := UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f hp) (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f) (mem_ball_zero_iff.mp hsmall)
  rw [← ha] at sums
  simp only [smul_eq_mul] at sums
  simpa only [PadicDisc.pack, HahnSeries.single_zero_one, one_mul, zpow_zero, intSeriesC]
    using PadicDisc.pack_eval (b := 0) (show q ≠ 0 from hq) sums

theorem coefficients_integral_series (a : PowerSeries ℤ) :
    FourierBaseChange.coefficients ℂ (intSeriesC ℚ a) = intSeriesC ℂ a := by
  change FourierBaseChange.coefficients ℂ
    ((PowerSeries.map (Int.castRingHom ℚ) a : PowerSeries ℚ) : LaurentSeries ℚ) =
    ((PowerSeries.map (Int.castRingHom ℂ) a : PowerSeries ℂ) : LaurentSeries ℂ)
  ext i
  rw [FourierBaseChange.coefficients_apply, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp

/-- The Fourier expansion of a ratio of equal-weight integral forms on Γ₁(N)
is the value of the tower generator represented by their analytic quotient. -/
theorem ratio_generator {N : ℕ} [NeZero N] {k : ℤ} (f g : ModularForm (Gamma1 N) k)
    {a b : PowerSeries ℤ} (ha : IsIntegralQExp f a) (hb : IsIntegralQExp g b) :
    ∃ i : TowerGenerator, i.f = (f : ℍ → ℂ) / (g : ℍ → ℂ) ∧
      i.value.val = laurentAt one_pos (FourierBaseChange.coefficients ℂ
        (intSeriesC ℚ a / intSeriesC ℚ b)) := by
  let F := cuspFunction 1 f
  let G := cuspFunction 1 g
  let Y := F / G
  let r := intSeriesC ℚ a / intSeriesC ℚ b
  let u := FourierBaseChange.coefficients ℂ r
  let h := (f : ℍ → ℂ) / (g : ℍ → ℂ)
  have hp := period_one N
  have fhol := (ModularFormClass.analyticAt_cuspFunction_zero f one_pos hp).meromorphicAt
  have ghol := (ModularFormClass.analyticAt_cuspFunction_zero g one_pos hp).meromorphicAt
  have ym : MeromorphicAt Y 0 := fhol.div ghol
  have yv (z : ℍ) : h z = Y (Periodic.qParam 1 z) := by
    change f z / g z = F _ / G _
    rw [show F (Periodic.qParam 1 z) = f z from
      SlashInvariantFormClass.eq_cuspFunction f z hp one_ne_zero,
      show G (Periodic.qParam 1 z) = g z from
      SlashInvariantFormClass.eq_cuspFunction g z hp one_ne_zero]
  have ev : CuspEval u Y := by
    have inv := eval_inv ghol (cusp_evaluation g hb)
    filter_upwards [cusp_evaluation f ha, inv, self_mem_nhdsWithin] with q ef eg nq
    simpa only [u, r, map_div₀, coefficients_integral_series, Y, F, G, div_eq_mul_inv,
      Pi.mul_apply, Pi.inv_apply] using ef.mul (show q ≠ 0 from nq) eg
  have vals (z : ℍ) : h z = Y (Periodic.qParam ((1 : ℕ) : ℝ) z) := by
    simpa only [Nat.cast_one] using yv z
  obtain ⟨x, rep⟩ := represents_of_arithmetic_laurent (w := 1) (f := h) (u := u)
    one_pos ⟨Y,ym,vals⟩ vals ev
    (fun j ↦ isAlgebraic_ratCast ℚ (r.coeff j))
  obtain ⟨Z,_,zv,ze⟩ := rep.evaluates
  have same := cusp_parameter_agree (w := 1) one_pos fun z ↦ (zv z).symm.trans (vals z)
  have eqn : classicalLaurent x = u := by
    apply sub_eq_zero.mp
    apply eq_zero_of_zero_germ
    filter_upwards [ze, ev, same] with q a' b' e
    simpa only [e, sub_self] using a'.sub b'
  obtain ⟨w, hw, fw⟩ := exists_weakForms_of_modularForm f
  obtain ⟨v, hv, gv⟩ := exists_weakForms_of_modularForm g
  have hg : IsCongruenceMeromorphicFunction h :=
    isCongruenceMeromorphicFunction_div hw hv fw gv
      (congruence_of_modularForm (Gamma1_is_congruence N) f)
      (congruence_of_modularForm (Gamma1_is_congruence N) g)
  exact ⟨⟨1,h,hg,x,rep⟩, rfl, (laurentAt_classical one_pos x).symm.trans
    (congrArg (laurentAt one_pos) eqn)⟩

end OggCES.J1.Fourier

