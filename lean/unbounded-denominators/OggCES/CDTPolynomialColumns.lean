module

public import OggCES.CDTJetEstimates
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Independence over the rational parameter field produces the columns
p^k f_i of the CDT auxiliary function. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT

open Finset Polynomial
open scoped Polynomial

/-- Any finite box of coefficients of a dependence over ℤ would give a
polynomial dependence on the original functions over ℚ(p). -/
theorem independent_parameter_columns {I K : Type*} [Fintype I] [Field K] [Algebra (RatFunc ℚ) K]
    (embed : PowerSeries ℤ →+* K) (p : PowerSeries ℤ)
    (parameter : embed p = algebraMap (RatFunc ℚ) K RatFunc.X) (f : I → PowerSeries ℤ)
    (indep : LinearIndependent (RatFunc ℚ) (fun i ↦ embed (f i))) (D : ℕ) :
    LinearIndependent ℤ (fun (j : I × Fin D) n ↦ (p^j.2.val * f j.1).coeff n) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let P (i : I) : ℚ[X] := ∑ k : Fin D, monomial k.val (c (i,k) : ℚ)
  have inSeries : ∑ j : I × Fin D, c j • (p^j.2.val * f j.1) = 0 := by
    ext n
    have h := congrFun hc n
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h
    simpa only [map_sum, map_zsmul, map_zero] using h
  have scal (i : I) : algebraMap ℚ[X] (RatFunc ℚ) (P i) =
      ∑ k : Fin D, (c (i,k) : RatFunc ℚ) * RatFunc.X ^ k.val := by
    simp [P, ← C_mul_X_pow_eq_monomial]
  have mapped := congrArg embed inSeries
  have dep : ∑ i, (algebraMap ℚ[X] (RatFunc ℚ) (P i)) • embed (f i) = 0 := by
    simpa only [scal, Algebra.smul_def, map_sum, map_mul, map_intCast, map_pow,
      Finset.sum_mul, Fintype.sum_prod_type, map_zsmul, zsmul_eq_mul, map_zero, parameter,
      mul_assoc] using mapped
  have zero (i : I) : P i = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    simpa using Fintype.linearIndependent_iff.mp indep _ dep i
  rintro ⟨i,k⟩
  have h := congrArg (fun Q : ℚ[X] ↦ Q.coeff k.val) (zero i)
  simpa [P, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.ext_iff.symm] using h

end OggCES.CDT
