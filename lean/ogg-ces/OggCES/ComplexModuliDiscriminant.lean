import OggCES.JOrbitUniformization
import OggCES.ComplexCyclicIsogeny
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Outside the roots of an explicit nonzero polynomial in j, a point of the
modular equation determines the lattice chain up to homothety. -/

section
noncomputable section
namespace OggCES.J0.ModularEquation

open Function Polynomial UpperHalfPlane PlaneNormalization CongruenceSubgroup
open scoped MatrixGroups Polynomial
attribute [local instance] PlaneNormalization.polynomialOnPlane
variable {N : ℕ} [NeZero N] (hn : 0 < N)
local instance : Fintype (GammaZeroCosets N) := Subgroup.fintypeQuotientOfFiniteIndex

def branchDiscriminant : ℂ[X] :=
  let P := minpoly ℂ[X] (second ℂ N hn.ne')
  P.resultant P.derivative

theorem branchDiscriminant_regular (z : ℍ) :
    (branchDiscriminant hn).eval (analyticJ z) ≠ 0 ↔
      Injective (fun i : GammaZeroCosets N ↦ analyticJBranch hn i z) := by
  classical
  let P := minpoly ℂ[X] (second ℂ N hn.ne')
  let φ := evalRingHom (analyticJ z)
  let Q := P.map φ
  have mon : P.Monic := minpoly.monic (second_integral ℂ N hn.ne')
  have deg : Q.natDegree = P.natDegree := mon.natDegree_map φ
  have der : Q.derivative.natDegree = P.derivative.natDegree := by rw [natDegree_derivative,natDegree_derivative,deg]
  have res : (branchDiscriminant hn).eval (analyticJ z) = Q.resultant Q.derivative := by
    change φ (P.resultant P.derivative) = _
    rw [deg,der,← resultant_map_map,derivative_map]
  have mQ : Q.Monic := mon.map φ
  have crit : Q.resultant Q.derivative ≠ 0 ↔ Q.Separable := by
    constructor
    · intro h
      by_contra hq
      exact h (resultant_eq_zero_iff.mpr ⟨Or.inl mQ.ne_zero,hq⟩)
    · exact fun h ↦ resultant_ne_zero _ _ h
  rw [res,crit]
  change (P.map φ).Separable ↔ _
  rw [show P.map φ = _ from complex_minpoly_orbit hn z]
  exact separable_prod_X_sub_C_iff

theorem branchDiscriminant_ne_zero : branchDiscriminant hn ≠ 0 := by
  obtain ⟨z,hz⟩ := exists_analyticJBranch_separating_point N hn
  have h := (branchDiscriminant_regular hn z).mpr hz
  rintro he
  simp [he] at h

theorem regular_pair_iff {z w : ℍ}
    (reg : (branchDiscriminant hn).eval (analyticJ z) ≠ 0) :
    (analyticJ z = analyticJ w ∧ analyticJ (dilatePoint N hn z) = analyticJ (dilatePoint N hn w)) ↔
      Periods.equivalent N z w := by
  rw [Periods.equivalent_iff]
  constructor
  · rintro ⟨jval,nval⟩
    obtain ⟨g,rfl⟩ := (JUniformization.j_eq_iff z w).mp jval
    have eq : (QuotientGroup.mk g⁻¹ : GammaZeroCosets N) = QuotientGroup.mk (1 : SL(2,ℤ)) := by
      apply (branchDiscriminant_regular hn z).mp reg
      simpa only [analyticJBranch_mk,inv_inv,inv_one,one_smul] using nval.symm
    exact ⟨g,by simpa only [inv_inv,mul_one] using QuotientGroup.eq.mp eq,rfl⟩
  · rintro ⟨g,mem,rfl⟩
    exact ⟨(analyticJ_invariant g z).symm,(analyticJ_dilate_invariant hn mem z).symm⟩

end OggCES.J0.ModularEquation
