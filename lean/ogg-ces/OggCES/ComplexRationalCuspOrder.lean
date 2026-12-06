import OggCES.ComplexCuspTranslation
import OggCES.RationalOpenUnitShape

/-! The valuation at a complex cusp agrees on the rational function field
with the Puiseux order in the full congruence tower, at the common width N. -/

section
noncomputable section
namespace OggCES.J0.ComplexCusp
open Function Filter UpperHalfPlane Polynomial ComplexFourier GlobalTate FourierBaseChange FourierGalois
open PlaneNormalization DiscCenter RationalUnit CongruenceFourier LaurentEvaluation TraceCongruence
open IntegralFourier ModularForm CongruenceSubgroup WithZero
open scoped MatrixGroups Topology Polynomial
attribute [local instance] planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  polynomialOnPlane PlaneNormalization.planeTower
variable {N : ℕ} (hn : 0<N)
local notation "FF" => field ℂ N hn.ne'
local notation "B" => plane ℂ N hn.ne'

theorem meromorphic_of_germ {G : ℂ → ℂ} {u : germs (0:ℂ)}
    (eqn : u.val = (G : Germ (𝓝[≠] (0:ℂ)) ℂ)) : MeromorphicAt G 0 := by
  obtain ⟨F,m,eq⟩ := u.property
  exact (MeromorphicAt.meromorphicAt_congr (Germ.coe_eq.mp (eq.trans eqn))).mp m

theorem valuation_rational (f : Functions N) (g : SL(2,ℤ)) :
    ∃ t : ℤ, cuspVal hn g (rationalInclusion ℂ N hn.ne' (FourierDivisor.function hn.ne' f.toMul.val)) = exp (-t) ∧
      cuspOrder f.toMul.val g = (t:ℚ)/N := by
  obtain ⟨A,D,nd,series,interior⟩ := RationalUnit.presentation hn f
  let H := evaluateOnGammaZero hn A / evaluateOnGammaZero hn D
  let ā := algebraMap B FF (polynomial hn A)
  let d := algebraMap B FF (polynomial hn D)
  let x := rationalInclusion ℂ N hn.ne' (FourierDivisor.function hn.ne' f.toMul.val)
  have frac : x=ā/d := by
    apply Subtype.ext
    change coefficients ℂ (JFourier.asLaurent ℚ f.toMul.val.val) = (polynomial hn A).val / (polynomial hn D).val
    rw [coefficients_asLaurent,polynomial_val,polynomial_val]
    exact series
  have rep : RepresentsFourier f H := ⟨interior,by rw [series]; exact RationalUnit.eval_ratio hn A D⟩
  have modular := (plane_radicands_modular (r:=1) hn one_pos A D).1
  have inv (δ : SL(2,ℤ)) (mem : δ∈Gamma0 N) (z : ℍ) : H (δ • z)=H z := by
    simp only [H,Pi.div_apply,evaluateOnGammaZero,analyticJ_invariant,analyticJ_dilate_invariant hn mem]
  have per : Periodic (H ∘ ofComplex) (1:ℝ) := by simpa [gammaZeroCuspWidth,hn.ne'] using cuspPeriod hn inv 1
  have mer : MeromorphicAt (cuspFunction 1 H) 0 := by
    have eq : cuspFunction 1 H =ᶠ[𝓝[≠] (0:ℂ)] H ∘ invPoint := by
      filter_upwards [self_mem_nhdsWithin] with q nq
      exact Periodic.cuspFunction_eq_of_nonzero _ _ nq
    exact (MeromorphicAt.meromorphicAt_congr eq).mpr ((polynomial_cusp_meromorphic hn A).div (polynomial_cusp_meromorphic hn D))
  obtain ⟨i,fi,ei⟩ := generator_of_modular rep modular per mer
  let value (P : ℂ[X][X]) := fun q : ℂ ↦ evaluateOnGammaZero hn P (g • parameterPoint N q)
  have pol (P : ℂ[X][X]) : MeromorphicAt (value P) 0 := meromorphic_of_germ (polynomial_germ hn g P)
  have dn : polynomial hn D ≠ 0 := fun e ↦ nd ((polynomial_val hn D).symm.trans (congrArg Subtype.val e))
  let := plane_fractionField ℂ N hn.ne'
  have nd' : d≠0 := (map_ne_zero_iff _ (IsFractionRing.injective B FF)).mpr dn
  have nonzero : ∀ᶠ q in 𝓝[≠] (0:ℂ), value D q ≠ 0 := by
    apply (pol D).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro z
    exact (map_ne_zero (branch hn g)).mpr nd' (Subtype.ext ((polynomial_germ hn g D).trans (Germ.coe_eq.mpr z)))
  let F := fun z : ℍ ↦ H (g • z)
  have mF : MeromorphicAt (F ∘ parameterPoint N) 0 := (pol A).div (pol D)
  have repr : branch hn g x = germOf 0 (F ∘ parameterPoint N) mF := by
    rw [frac,map_div₀,div_eq_iff ((map_ne_zero (branch hn g)).mpr nd')]
    apply Subtype.ext
    change (branch hn g ā).val = (↑(F ∘ parameterPoint N) : Germ (𝓝[≠] (0:ℂ)) ℂ) * (branch hn g d).val
    rw [show (branch hn g ā).val = (value A : Germ (𝓝[≠] (0:ℂ)) ℂ) from polynomial_germ hn g A,
      show (branch hn g d).val = (value D : Germ (𝓝[≠] (0:ℂ)) ℂ) from polynomial_germ hn g D]
    apply Germ.coe_eq.mpr
    filter_upwards [nonzero] with q nq
    exact (div_mul_cancel₀ (value A q) nq).symm
  have mp : MeromorphicAt (cuspFunction N F) 0 := (MeromorphicAt.meromorphicAt_congr (parameter_germ N F)).mpr mF
  have periodic (P : ℂ[X][X]) : Periodic ((fun z : ℍ ↦ evaluateOnGammaZero hn P (g • z)) ∘ ofComplex) (N:ℝ) := by
    have v := plane_period hn g (polynomial hn P)
    rw [planeFunction_polynomial] at v
    exact v
  obtain ⟨t,ord,order⟩ := order_at_width fi ei g hn mp ((periodic A).div (periodic D))
  refine ⟨t,?_,order⟩
  change expNegOrder (germOrder 0 (branch hn g x).val) = _
  rw [repr]
  change expNegOrder (meromorphicOrderAt (F ∘ parameterPoint N) 0) = _
  rw [← meromorphicOrderAt_congr (parameter_germ N F),ord,expNegOrder_coe]

theorem rational_valuation_denominator [NeZero N] (f : Functions N) {g h : SL(2,ℤ)}
    (den : cuspLevelDivisor N hn g=cuspLevelDivisor N hn h) :
    cuspVal hn g (rationalInclusion ℂ N hn.ne' (FourierDivisor.function hn.ne' f.toMul.val)) =
    cuspVal hn h (rationalInclusion ℂ N hn.ne' (FourierDivisor.function hn.ne' f.toMul.val)) := by
  obtain ⟨s,v,es⟩ := valuation_rational hn f g
  obtain ⟨t,w,et⟩ := valuation_rational hn f h
  have e := (es.symm.trans (cuspOrder_denominator f.toMul.val den)).trans et
  have same : s=t := by
    have nonzero : (N:ℚ)≠0 := by exact_mod_cast hn.ne'
    field_simp [nonzero] at e
    exact_mod_cast e
  rw [v,w,same]

end OggCES.J0.ComplexCusp
