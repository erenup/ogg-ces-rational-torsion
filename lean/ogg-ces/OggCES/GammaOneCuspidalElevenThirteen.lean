import OggCES.GammaOneFullBernoulliMatrix
import OggCES.GammaOneSmith11Data
import OggCES.GammaOneSmith13Data

/-! # Rational cuspidal classes at levels 11 and 13 -/

noncomputable section
namespace OggCES.J1.Cuspidal

namespace At11

/-- The geometric divisor matrix at level 11. -/
theorem bernoulliMatrix_eq : fullBernoulliMatrix (N:=11) (by decide) (by decide) = Smith11.divisorMatrix :=
  OggCES.IntegerCokernel.eq_of_tableEq (by decide +kernel)

/-- The rational cuspidal group is cyclic of order 5. -/
def rationalCuspidalEquiv : rationalCuspidalClasses 11 ≃+ ZMod 5 := by
  let E := fullBernoulliMatrixEquiv (N:=11) (by decide) (by decide) (by decide)
  rw [bernoulliMatrix_eq] at E
  exact (E.trans Smith11.integerQuotientEquiv).trans (AddEquiv.piUnique _)

end At11

namespace At13

/-- The geometric divisor matrix at level 13. -/
theorem bernoulliMatrix_eq : fullBernoulliMatrix (N:=13) (by decide) (by decide) = Smith13.divisorMatrix :=
  OggCES.IntegerCokernel.eq_of_tableEq (by decide +kernel)

/-- The rational cuspidal group is cyclic of order 19. -/
def rationalCuspidalEquiv : rationalCuspidalClasses 13 ≃+ ZMod 19 := by
  let E := fullBernoulliMatrixEquiv (N:=13) (by decide) (by decide) (by decide)
  rw [bernoulliMatrix_eq] at E
  exact (E.trans Smith13.integerQuotientEquiv).trans (AddEquiv.piUnique _)

end At13

end OggCES.J1.Cuspidal

