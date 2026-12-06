import OggCES.GammaOneFullBernoulliMatrix
import OggCES.GammaOneSmith25Data
import Mathlib.Algebra.Ring.Fin
import OggCES.GammaOneActualAppendixQuotients

/-! # The invariant factors of the rational cuspidal class group of X₁(25) -/

noncomputable section
namespace OggCES.J1.Cuspidal.At25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- The entries of the certificate are the signed geometric cusp orders. -/
theorem bernoulliMatrix_eq : fullBernoulliMatrix (N:=25) (by decide) (by decide) = Smith25.divisorMatrix :=
  OggCES.IntegerCokernel.eq_of_tableEq (by decide +kernel)

/-- Invariant factors of the subgroup of the rational Jacobian represented by
Galois-invariant cuspidal divisors of degree zero. -/
def rationalCuspidalEquiv : rationalCuspidalClasses 25 ≃+ ZMod 227555 := by
  let E := fullBernoulliMatrixEquiv (N:=25) (by decide) (by decide) (by decide)
  rw [bernoulliMatrix_eq] at E
  refine (E.trans Smith25.integerQuotientEquiv).trans ?_
  exact AddEquiv.piUnique _

/-- Differences of rational cusps on X₁(25) generate a cyclic group of order 227555. -/
def cuspDifferencesEquiv : rationalCuspDifferences 25 ≃+ ZMod 227555 := by
  rw [← rationalCuspidal_eq_differences]
  exact rationalCuspidalEquiv

end OggCES.J1.Cuspidal.At25

