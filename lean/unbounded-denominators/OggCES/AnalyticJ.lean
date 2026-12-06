module

public import OggCES.IntegralFourier
public import OggCES.EtaExpansion

/-! # The analytic j-invariant and its simple Fourier pole -/

@[expose] public section
noncomputable section

namespace OggCES.J0

open UpperHalfPlane ModularForm EisensteinSeries Function
open scoped MatrixGroups Topology Manifold

/-- Classical analytic j-invariant, expressed through normalized modular forms. -/
def analyticJ (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

theorem analyticJ_invariant (g : SL(2,ℤ)) (z : ℍ) : analyticJ (g • z) = analyticJ z := by
  have e4 : E₄ (g • z) = ((g 1 0 : ℂ) * z + g 1 1)^ (4 : ℤ) * E₄ z := by
    apply (ModularForm.slash_action_eq'_iff _ _ _ _).mp
    exact congrFun (E₄.slash_action_eq' _ ⟨g,rfl⟩) z
  have delta : discriminant (g • z) = ((g 1 0 : ℂ)*z+g 1 1) ^ (12 : ℤ) * discriminant z := by
    apply (ModularForm.slash_action_eq'_iff _ _ _ _).mp
    exact congrFun (SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
      discriminant_T_invariant g) z
  have nz : (g 1 0 : ℂ)*z + g 1 1 ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  simp only [analyticJ,e4,delta, mul_pow]
  norm_num [← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ nz)

/-- The regular factor of the Laurent expansion of j at the standard cusp. -/
def analyticJUnit (q : ℂ) : ℂ := cuspFunction 1 E₄ q ^ 3 / eulerUnit q ^ 24

theorem analyticJUnit_analytic : AnalyticAt ℂ analyticJUnit 0 := by
  have he := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hu : AnalyticAt ℂ eulerUnit 0 :=
    ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
  exact (he.pow 3).div (hu.pow 24) (by simp)

@[simp] theorem analyticJUnit_zero : analyticJUnit 0 = 1 := by
  have e : cuspFunction 1 E₄ 0 = 1 := by
    simpa [qExpansion_coeff] using (E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2,rfl⟩)
  simp [analyticJUnit,e]

theorem analyticJ_eq_unit_div_q (z : ℍ) :
    analyticJ z = analyticJUnit (Periodic.qParam 1 z) / Periodic.qParam 1 z := by
  have eqE := eq_cuspFunction z (one_ne_zero : (1:ℝ) ≠ 0)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
  have hprod := (ModularForm.multipliableLocallyUniformlyOn_eta.multipliable z.coe_im_pos).tprod_pow 24
  unfold analyticJ analyticJUnit
  rw [← eqE, discriminant_eq_q_prod, hprod]
  change _ / (Periodic.qParam 1 z * (eulerUnit (Periodic.qParam 1 z))^24) = _
  rw [div_div, mul_comm (Periodic.qParam 1 z)]

end OggCES.J0
