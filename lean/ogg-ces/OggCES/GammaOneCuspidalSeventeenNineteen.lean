import OggCES.GammaOneFullBernoulliMatrix
import OggCES.GammaOneSmith17Data
import OggCES.GammaOneSmith19Data

/-! # The rational cuspidal subgroups at levels 17 and 19 -/

noncomputable section
namespace OggCES.J1.Cuspidal

namespace At17

theorem bernoulliMatrix_eq : fullBernoulliMatrix (N := 17) (by decide) (by decide) = Smith17.divisorMatrix :=
  OggCES.IntegerCokernel.eq_of_tableEq (by decide +kernel)

/-- The rational cuspidal subgroup at level seventeen is cyclic of order 584. -/
def rationalCuspidalEquiv : rationalCuspidalClasses 17 ≃+ ZMod 584 := by
  let E := fullBernoulliMatrixEquiv (N := 17) (by decide) (by decide) (by decide)
  rw [bernoulliMatrix_eq] at E
  exact (E.trans Smith17.integerQuotientEquiv).trans (AddEquiv.piUnique _)

end At17

namespace At19

theorem bernoulliMatrix_eq : fullBernoulliMatrix (N := 19) (by decide) (by decide) = Smith19.divisorMatrix :=
  OggCES.IntegerCokernel.eq_of_tableEq (by decide +kernel)

/-- The rational cuspidal subgroup at level nineteen is cyclic of order 4383. -/
def rationalCuspidalEquiv : rationalCuspidalClasses 19 ≃+ ZMod 4383 := by
  let E := fullBernoulliMatrixEquiv (N := 19) (by decide) (by decide) (by decide)
  rw [bernoulliMatrix_eq] at E
  exact (E.trans Smith19.integerQuotientEquiv).trans (AddEquiv.piUnique _)

end At19
end OggCES.J1.Cuspidal
