import OggCES.GammaOneArchimedeanOrders
import OggCES.GammaOneWidthOneCusp
import Theorems.Thm_ModularCurve_isIntegral_adjoin_jqModC_qExpansion_div_of_forall_isBoundedUnder
import Theorems.Thm_ModularCurve_isIntegral_adjoin_of_isIntegral_adjoin_coeffMap
import Theorems.Thm_ModularCurve_coeffMap_coeffEmb_of_ringHom
import Theorems.Thm_AlgebraicCurve_isIntegral_adjoin_intermediateField_mk
import Theorems.Thm_AlgebraicCurve_Place_ord_nonneg_of_isIntegral_adjoin_of_ord_nonneg

/-! # From holomorphic nonvanishing to a unit on the geometric open modular curve -/

noncomputable section

namespace OggCES.J1.Cuspidal

open OggCES.J0 OggCES.J1.Fourier ModularCurve AlgebraicCurve UpperHalfPlane Function Filter
  CongruenceFourier ModularForm CongruenceSubgroup
open scoped MatrixGroups Topology
local notation "C" => AlgebraicClosure ℚ

/-- Integrality over the j-line after complex Fourier base change implies regularity
at every geometric open place of X₁(N). -/
theorem ord_nonneg_of_integral_complex {N : ℕ} [NeZero N] (x : x1FunctionField N)
    (integral : IsIntegral (Algebra.adjoin ℂ {jqModC ℂ}) (FourierBaseChange.coefficients ℂ x.val))
    (w : GeometricPlace N) (regular : 0 ≤ w.ord (geometricJ N)) :
    0 ≤ w.ord (rationalFunctionHom (x1FunctionField N) x) := by
  let σ : C →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let y := rationalFunctionHom (x1FunctionField N) x
  have down : IsIntegral (Algebra.adjoin C {(geometricJ N).val}) y.val := by
    apply isIntegral_adjoin_of_isIntegral_adjoin_coeffMap σ.toRingHom
    change IsIntegral (Algebra.adjoin ℂ {coeffMap σ.toRingHom (jqModC C)})
      (coeffMap σ.toRingHom (coeffEmb C x.val))
    have j : coeffMap σ.toRingHom (jqModC C) = jqModC ℂ := map_jqModC σ.toRingHom
    rw [j,coeffMap_coeffEmb_of_ringHom,UpstreamModular.coeffEmb_eq]
    exact integral
  exact w.ord_nonneg_of_isIntegral_adjoin_of_ord_nonneg
    (isIntegral_adjoin_intermediateField_mk (x1FunctionFieldBar N) (geometricJ N).property y.property down) regular

private theorem ratio_limit {N : ℕ} [NeZero N] {k : ℤ} (A B : ModularForm (Gamma1 N) k)
    (i j : TowerGenerator) (hj : j.f = (A:ℍ→ℂ)/(B:ℍ→ℂ)) (equal : j.value=i.value)
    (continuous : Continuous i.f) (τ : ℍ) :
    Tendsto (fun z : ℍ ↦ A z/B z) (𝓝[≠] τ) (𝓝 (i.f τ)) := by
  have same := congrArg (interiorGerm τ) equal
  rw [interiorGerm_generator,interiorGerm_generator] at same
  have eqn : (j.f ∘ ofComplex) =ᶠ[𝓝[≠] (τ:ℂ)] (i.f ∘ ofComplex) :=
    Germ.coe_eq.mp (congrArg Subtype.val same)
  have inc : Tendsto (fun z : ℍ ↦ (z:ℂ)) (𝓝[≠] τ) (𝓝[≠] (τ:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨UpperHalfPlane.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun e ↦ hz (UpperHalfPlane.ext e)
  apply (continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [inc.eventually eqn] with z hz
  simpa only [comp_apply,ofComplex_apply,hj,Pi.div_apply] using hz.symm

/-- A rational Γ₁(N) function with a continuous nowhere-vanishing representative
in the meromorphic tower is a unit on the entire geometric open curve. -/
theorem open_unit_of_nonvanishing_generator {N : ℕ} [NeZero N] (x : (x1FunctionField N)ˣ)
    (i : TowerGenerator) (rep : (towerEmbedding N x.val).val = i.value)
    (continuous : Continuous i.f) (nv : ∀ z, i.f z ≠ 0)
    (w : GeometricPlace N) (hw : 0 ≤ w.ord (geometricJ N)) :
    w.ord (rationalFunctionHom (x1FunctionField N) x.val) = 0 := by
  have per : (1:ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]
    exact AddSubgroup.mem_zmultiples 1
  obtain ⟨k,A,B,a,b,ha,hb,bnz,fx⟩ :=
    (mem_qExpFunctionFieldC_rat_iff_mem_intFormRatiosC (Gamma1 N) per x.val.val).mp x.val.property
  obtain ⟨j,func,val⟩ := ratio_generator A B ha hb
  have eqn : j.value = i.value := (Subtype.ext (val.trans (by rw [towerEmbedding_val,fx])) :
    j.value=(towerEmbedding N x.val).val).trans rep
  have lim := ratio_limit A B i j func eqn continuous
  have denom : B ≠ 0 := by
    intro zero
    have hz : b=0 := hb.unique (by rw [zero]; exact isIntegralQExp_zero)
    exact bnz (by rw [hz,intSeriesC_zero])
  have numer : A ≠ 0 := by
    intro zero
    have hz : a=0 := ha.unique (by rw [zero]; exact isIntegralQExp_zero)
    apply x.ne_zero
    apply Subtype.ext
    rw [fx,hz,intSeriesC_zero,zero_div]
    rfl
  have f := isIntegral_adjoin_jqModC_qExpansion_div_of_forall_isBoundedUnder N (Gamma1 N) le_rfl A B denom
    (fun τ ↦ (lim τ).norm.isBoundedUnder_le)
  have inv := isIntegral_adjoin_jqModC_qExpansion_div_of_forall_isBoundedUnder N (Gamma1 N) le_rfl B A numer
    (fun τ ↦ (by simpa only [inv_div] using ((lim τ).inv₀ (nv τ)).norm.isBoundedUnder_le))
  have valC : FourierBaseChange.coefficients ℂ x.val.val =
      (HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 A))/(HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 B)) := by
    rw [fx,map_div₀,coefficients_integral_series,coefficients_integral_series,← ha,← hb]
    rfl
  have lo := ord_nonneg_of_integral_complex x.val (valC.symm ▸ f) w hw
  have hi : 0 ≤ w.ord (rationalFunctionHom (x1FunctionField N) x.val⁻¹) := by
    apply ord_nonneg_of_integral_complex _ ?_ w hw
    change IsIntegral _ (FourierBaseChange.coefficients ℂ (x.val.val)⁻¹)
    rw [map_inv₀,valC,inv_div]
    exact inv
  rw [map_inv₀,w.ord_inv] at hi
  omega

end OggCES.J1.Cuspidal
