import OggCES.TernaryEtaTransformations
import OggCES.JFourierBridge
import OggCES.CuspBranchAtWidth

/-! # Integral Laurent expansions of the cubic multipliers

Both functions have a simple pole in Q = exp(2πiz/3). After multiplying
by Q their Taylor series have integer coefficients and constant one. -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open UpperHalfPlane Function ModularForm EisensteinSeries PowerSeries

/-- A unit-leading integral Laurent expansion with pole order one at width three. -/
structure WidthThreeExpansion (F : ℍ → ℂ) where
  regular : ℂ → ℂ
  analytic : AnalyticAt ℂ regular 0
  at_zero : regular 0 = 1
  series : PowerSeries ℤ
  taylor : taylorAtZero regular = map (Int.castRingHom ℂ) series
  values : ∀ z : ℍ, F z = (Periodic.qParam 3 z)^(-1:ℤ) * regular (Periodic.qParam 3 z)

private def third (z : ℍ) : ℍ := ⟨(z:ℂ)/3, by simpa using z.im_pos⟩

private theorem third_param (z : ℍ) : Periodic.qParam 1 (third z) = Periodic.qParam 3 z := by
  unfold Periodic.qParam
  congr 1
  simp [third]
  ring

private theorem param_cube (z : ℍ) : (Periodic.qParam 3 z)^3 = Periodic.qParam 1 z := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem divsThree : (3:ℕ).divisors = {1,3} := by decide
private theorem divsNine : (9:ℕ).divisors = {1,3,9} := by decide

private def jWeights (d : ℕ) : ℤ := if d = 3 then -8 else 0
private def bWeights (d : ℕ) : ℤ := if d = 3 then 4 else if d = 9 then -4 else 0

private theorem j_eta (z : ℍ) :
    (eta z ^ 8)⁻¹ = (Periodic.qParam 3 z)^(-1:ℤ) * etaUnitAtZero 3 jWeights (Periodic.qParam 3 z) := by
  have eqn := etaProduct_eq_leading_mul_unit 3 jWeights (-1) (by norm_num [divsThree,jWeights]) (third z)
  rw [third_param] at eqn
  rw [← eqn]
  have tr : (3:ℂ)*(third z:ℂ) = z := by change 3*((z:ℂ)/3)=z; ring
  norm_num [etaProduct,divsThree,jWeights,tr]

private theorem b_eta (z : ℍ) :
    etaQuotient z = (Periodic.qParam 3 z)^(-1:ℤ) * etaUnitAtZero 9 bWeights (Periodic.qParam 3 z) := by
  have eqn := etaProduct_eq_leading_mul_unit 9 bWeights (-1) (by norm_num [divsNine,bWeights]) (third z)
  rw [third_param] at eqn
  rw [← eqn]
  have tr : (3:ℂ)*(third z:ℂ) = z := by change 3*((z:ℂ)/3)=z; ring
  have ni : (9:ℂ)*(third z:ℂ) = 3*(z:ℂ) := by change 9*((z:ℂ)/3)=3*z; ring
  norm_num [etaQuotient,etaProduct,divsNine,bWeights,tr,ni,div_pow,div_eq_mul_inv,mul_pow]

def etaQuotient_expansion : WidthThreeExpansion etaQuotient where
  regular := etaUnitAtZero 9 bWeights
  analytic := analyticAt_etaUnitAtZero .. 
  at_zero := etaUnitAtZero_zero ..
  series := (etaUnitAtZero_integral_series 9 bWeights).choose.val
  taylor := (etaUnitAtZero_integral_series 9 bWeights).choose_spec
  values := b_eta

/-- The width-three expansion for E₄/η⁸, with the Eisenstein series
expanded after Q ↦ Q³. -/
def gammaTwo_expansion : WidthThreeExpansion gammaTwo := by
  let E := cuspFunction 1 E₄
  let B := etaUnitAtZero 3 jWeights
  have hE : AnalyticAt ℂ E 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hE3 : AnalyticAt ℂ (fun q : ℂ ↦ E (q^3)) 0 := by
    exact (show AnalyticAt ℂ E ((0:ℂ)^3) by simpa using hE).comp (f:=fun q : ℂ ↦ q^3) (analyticAt_id.pow 3)
  have e0 : E 0 = 1 := by
    simpa [E,qExpansion_coeff] using (E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2,rfl⟩)
  have Eseries : taylorAtZero E = map (Int.castRingHom ℂ) IntegralFourier.e4 := by
    rw [← IntegralFourier.qExpansion_e4]
    ext n
    simp [E,taylorAtZero,qExpansion_coeff]
  let weights := (etaUnitAtZero_integral_series 3 jWeights).choose
  have tB : taylorAtZero B = map (Int.castRingHom ℂ) weights.val :=
    (etaUnitAtZero_integral_series 3 jWeights).choose_spec
  refine ⟨(fun q : ℂ ↦ E (q^3))*B,hE3.mul (analyticAt_etaUnitAtZero ..),?_,
    expand 3 (by decide) IntegralFourier.e4 * weights.val,?_,?_⟩
  · simp [B,e0]
  · rw [taylorAtZero_mul hE3 (analyticAt_etaUnitAtZero ..),PadicDisc.taylor_at_power hE (by decide),
      Eseries,tB,map_mul,map_expand]
  · intro z
    have e : E ((Periodic.qParam 3 z)^3) = E₄ z := by
      rw [param_cube]
      exact eq_cuspFunction z (one_ne_zero : (1:ℝ) ≠ 0) (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
    change E₄ z / (eta z)^8 = _ * (E _ * B _)
    rw [div_eq_mul_inv,j_eta,e]
    ring

end OggCES.J0.CubicCharacter
