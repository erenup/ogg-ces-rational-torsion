import OggCES.GammaOneYangGeometricOrders
import OggCES.GammaOneAppendixLattices
import Mathlib.Algebra.BigOperators.Intervals

/-! # Arithmetic coordinates for the geometric Bernoulli formula -/

noncomputable section
namespace OggCES.J1.Cuspidal

open OggCES.J1.Yang

private theorem sumTo_eq_Icc (m : ℕ → ℤ) (n : ℕ) : sumTo m n = ∑ i ∈ Finset.Icc 1 n, m i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,ih,Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]

/-- The two divisibility conditions in the numerical computation define the Yang lattice. -/
theorem admissible_iff_yangLattice (N : ℕ) (m : ℕ → ℤ) :
    admissible N ((N-1)/2) m ↔ YangLattice N m := by
  simp only [admissible,sumTo_eq_Icc,YangLattice,total,squareMoment,moment,indices,one_mul,pow_two]

/-- The recursively summed integer row is the Bernoulli numerator on the geometric cusp. -/
theorem numerator_eq_cuspNumerator (N d x : ℕ) (m : ℕ → ℤ) :
    numerator ((N-1)/2) m d x = cuspNumerator N d x m := by
  rw [numerator,sumTo_eq_Icc,cuspNumerator,indices]
  apply Finset.sum_congr rfl
  intro g _
  have rem : (((g:ℤ)*(x:ℤ)) % (d:ℤ)).toNat = x*g % d := by
    rw [mul_comm (g:ℤ),← Int.natCast_mul,← Int.natCast_mod,Int.toNat_natCast]
  rw [OggCES.J1.bernoulliNumerator,rem,Yang.bernoulliNumerator]
  ring

/-- The numerator on the Fricke orbit is the unweighted sum of the exponents. -/
theorem numerator_zero_one (n : ℕ) (m : ℕ → ℤ) : numerator n m 1 0 = sumTo m n := by
  unfold numerator
  have h : (fun g ↦ OggCES.J1.bernoulliNumerator 1 0 g * m g) = m := by
    funext g
    simp [OggCES.J1.bernoulliNumerator]
  rw [h]

end OggCES.J1.Cuspidal
