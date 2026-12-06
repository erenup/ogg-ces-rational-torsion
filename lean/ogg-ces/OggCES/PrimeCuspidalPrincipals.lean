import PrimeCuspidal
import Theorems.Thm_AlgebraicCurve_Pic0_zsmul_mk

/-! # Coefficients at infinity of principal cuspidal divisors at prime level -/

noncomputable section
namespace ModularCurve.Cuspidal
open AlgebraicCurve

/-- The coefficient at infinity of every degree-zero principal cuspidal
divisor is divisible by the exact order of the difference of the two cusps. -/
theorem eisensteinNumerator_dvd_principal_cuspCoeff (p : ℕ) [Fact p.Prime]
    {D : Divisor.degZero (K:=AlgebraicClosure ℚ) (F:=modularFunctionFieldBar p)}
    (geo : D∈geometricDivisors p) (pri : Divisor.IsPrincipal D.val) :
    (eisensteinNumerator p:ℤ) ∣ D.val (cuspInftyBar p) := by
  obtain ⟨m,e⟩ := exists_zsmul_cuspidalDivisor p geo
  have kill : m • cuspidalClass p=0 := by
    rw [cuspidalClass_def,Pic0.zsmul_mk,← e,Pic0.mk_eq_zero_iff]
    exact pri
  have dvd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr kill
  rw [addOrderOf_cuspidalClass_eq_eisensteinNumerator p (sharpUnitInvariant p) (sharpUnitNecessary p)] at dvd
  have distinct := cuspZeroBar_ne_cuspInftyBar p (isFrickeAutFull_frickeInvolutionFull_prime p)
    (Fact.out : p.Prime).one_lt
  rw [e]
  simpa [coe_cuspidalDivisor₀,cuspidalDivisor_def,distinct] using (dvd_neg.mpr dvd)

end ModularCurve.Cuspidal

