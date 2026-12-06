import OggCES.GammaOneFullBernoulliMatrix
import OggCES.GammaOneSmith49Data
import Mathlib.Algebra.Ring.Fin

/-! # The invariant factors of the rational cuspidal class group of X₁(49) -/

noncomputable section
namespace OggCES.J1.Cuspidal.At49

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- The entries of the certificate are the signed geometric cusp orders. -/
theorem bernoulliMatrix_eq : fullBernoulliMatrix (N:=49) (by decide) (by decide) = Smith49.divisorMatrix :=
  OggCES.IntegerCokernel.eq_of_tableEq (by decide +kernel)

/-- Invariant factors of the subgroup of the rational Jacobian represented by
Galois-invariant cuspidal divisors of degree zero. -/
def rationalCuspidalEquiv : rationalCuspidalClasses 49 ≃+ ZMod 7 × ZMod 52367710906884085342 := by
  let E := fullBernoulliMatrixEquiv (N:=49) (by decide) (by decide) (by decide)
  rw [bernoulliMatrix_eq] at E
  refine (E.trans Smith49.integerQuotientEquiv).trans ?_
  exact (RingEquiv.piFinTwo _).toAddEquiv

end OggCES.J1.Cuspidal.At49

