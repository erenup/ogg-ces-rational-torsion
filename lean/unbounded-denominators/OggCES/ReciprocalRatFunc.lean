module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.Tactic

/-! The pole order at infinity of a rational function, computed on the reciprocal chart. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.ReciprocalRatFunc

open Polynomial IntermediateField IsDedekindDomain WithZero
open scoped Polynomial IntermediateField

variable (k : Type*) [Field k]

theorem invX_transcendental : Transcendental k (RatFunc.X : RatFunc k)⁻¹ := by
  rw [Transcendental,IsAlgebraic.inv_iff]
  exact RatFunc.transcendental_X

theorem invX_generates : k⟮(RatFunc.X : RatFunc k)⁻¹⟯ = ⊤ := by
  apply top_unique
  rw [← RatFunc.adjoin_X]
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.singleton_subset_iff]
  change (RatFunc.X : RatFunc k) ∈ k⟮(RatFunc.X : RatFunc k)⁻¹⟯
  have h : (RatFunc.X : RatFunc k)⁻¹ ∈ k⟮(RatFunc.X : RatFunc k)⁻¹⟯ :=
    IntermediateField.mem_adjoin_simple_self k ((RatFunc.X : RatFunc k)⁻¹)
  simpa only [inv_inv] using (k⟮(RatFunc.X : RatFunc k)⁻¹⟯).inv_mem h

/-- Reciprocal change of parameter on the rational function field. -/
def sigma : RatFunc k ≃ₐ[k] RatFunc k :=
  ((RatFunc.algEquivOfTranscendental _ (invX_transcendental k)).trans
    (IntermediateField.equivOfEq (invX_generates k))).trans IntermediateField.topEquiv

@[simp] theorem sigma_X : sigma k RatFunc.X = RatFunc.X⁻¹ :=
  RatFunc.algEquivOfTranscendental_X _ _

theorem sigma_poly (P : k[X]) :
    sigma k (algebraMap k[X] (RatFunc k) P) = aeval (RatFunc.X : RatFunc k)⁻¹ P := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← sigma_X k]
  exact (Polynomial.aeval_algHom_apply (sigma k) _ _).symm

@[simp] theorem sigma_sigma (x : RatFunc k) : sigma k (sigma k x) = x := by
  have h (P : k[X]) : sigma k (aeval (RatFunc.X : RatFunc k)⁻¹ P) =
      algebraMap k[X] (RatFunc k) P := by
    rw [← Polynomial.aeval_algHom_apply,map_inv₀,sigma_X,inv_inv,RatFunc.aeval_X_left_eq_algebraMap]
  conv_lhs => rw [← x.num_div_denom]
  rw [map_div₀,map_div₀,sigma_poly,sigma_poly,h,h,x.num_div_denom]

/-- The closed point defined by the ideal (X) in the reciprocal chart. -/
def origin : HeightOneSpectrum k[X] :=
  ⟨Ideal.span {X},(Ideal.span_singleton_prime X_ne_zero).mpr prime_X,
    (by simp)⟩

theorem eq_origin_of_X_mem (v : HeightOneSpectrum k[X]) (hX : X ∈ v.asIdeal) : v = origin k := by
  apply HeightOneSpectrum.ext
  exact ((origin k).isMaximal.eq_of_le v.isPrime.ne_top (v.asIdeal.span_singleton_le_iff_mem.mpr hX)).symm

theorem origin_degree : Module.finrank k (k[X] ⧸ (origin k).asIdeal) = 1 := by
  have e : (k[X] ⧸ (origin k).asIdeal) ≃ₐ[k] k := by
    change (k[X] ⧸ Ideal.span {(X : k[X])}) ≃ₐ[k] k
    exact (Ideal.quotientEquivAlgOfEq k (show Ideal.span {(X : k[X])} =
      Ideal.span {X - C (0 : k)} by rw [map_zero,sub_zero])).trans (quotientSpanXSubCAlgEquiv 0)
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]

theorem val_X : (origin k).valuation (RatFunc k) RatFunc.X = exp (-1 : ℤ) := by
  rw [← RatFunc.algebraMap_X,HeightOneSpectrum.valuation_of_algebraMap]
  exact (origin k).intValuation_singleton X_ne_zero rfl

theorem val_invX : (origin k).valuation (RatFunc k) RatFunc.X⁻¹ = exp (1 : ℤ) := by
  rw [map_inv₀,val_X,← exp_neg,neg_neg]

instance origin_trivial : ((origin k).valuation (RatFunc k)).IsTrivialOn k :=
  ⟨fun a ha ↦ by
    change (origin k).valuation _ (RatFunc.C a) = 1
    rw [← RatFunc.algebraMap_C,HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    change C a ∉ Ideal.span {(X : k[X])}
    simpa only [Ideal.mem_span_singleton,X_dvd_iff,coeff_C_zero] using ha⟩

theorem val_sigma_poly (P : k[X]) (hP : P ≠ 0) :
    (origin k).valuation (RatFunc k) (sigma k (algebraMap k[X] (RatFunc k) P)) =
      exp (P.natDegree : ℤ) := by
  rw [sigma_poly,Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X]
  · rw [val_invX,← exp_nsmul,nsmul_eq_mul,mul_one]
  · rw [val_invX,← exp_zero,exp_lt_exp]
    decide
  · exact hP

theorem val_sigma (x : RatFunc k) (hx : x ≠ 0) :
    (origin k).valuation (RatFunc k) (sigma k x) = exp x.intDegree := by
  conv_lhs => rw [← x.num_div_denom]
  rw [map_div₀,map_div₀,val_sigma_poly k x.num (RatFunc.num_ne_zero hx),
    val_sigma_poly k x.denom x.denom_ne_zero,← exp_sub]
  rfl

/-- The order of x on the reciprocal chart at its origin is the negative of its degree. -/
theorem order_sigma (x : RatFunc k) (hx : x ≠ 0) :
    -log ((origin k).valuation (RatFunc k) (sigma k x)) = -x.intDegree := by
  rw [val_sigma k x hx,log_exp]

end OggCES.J0.ReciprocalRatFunc
