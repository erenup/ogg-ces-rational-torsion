import OggCES.GammaOneFullBernoulliMatrix
import OggCES.GammaOneSmith121Data
import Mathlib.Algebra.Ring.Fin

/-! # The invariant factors of the rational cuspidal class group of X₁(121) -/

noncomputable section
namespace OggCES.J1.Cuspidal.At121

/-- The 81-digit factor ν in the appendix table. -/
def classNumberFactor : ℕ := 161242504749267267683816717872698199827732769529077149551713640748318220623184795

set_option maxRecDepth 65536

private theorem geometricRow0 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 0 = true := by decide +kernel

private theorem geometricRow1 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 1 = true := by decide +kernel

private theorem geometricRow2 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 2 = true := by decide +kernel

private theorem geometricRow3 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 3 = true := by decide +kernel

private theorem geometricRow4 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 4 = true := by decide +kernel

private theorem geometricRow5 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 5 = true := by decide +kernel

private theorem geometricRow6 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 6 = true := by decide +kernel

private theorem geometricRow7 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 7 = true := by decide +kernel

private theorem geometricRow8 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 8 = true := by decide +kernel

private theorem geometricRow9 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 9 = true := by decide +kernel

private theorem geometricRow10 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 10 = true := by decide +kernel

private theorem geometricRow11 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 11 = true := by decide +kernel

private theorem geometricRow12 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 12 = true := by decide +kernel

private theorem geometricRow13 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 13 = true := by decide +kernel

private theorem geometricRow14 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 14 = true := by decide +kernel

private theorem geometricRow15 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 15 = true := by decide +kernel

private theorem geometricRow16 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 16 = true := by decide +kernel

private theorem geometricRow17 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 17 = true := by decide +kernel

private theorem geometricRow18 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 18 = true := by decide +kernel

private theorem geometricRow19 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 19 = true := by decide +kernel

private theorem geometricRow20 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 20 = true := by decide +kernel

private theorem geometricRow21 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 21 = true := by decide +kernel

private theorem geometricRow22 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 22 = true := by decide +kernel

private theorem geometricRow23 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 23 = true := by decide +kernel

private theorem geometricRow24 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 24 = true := by decide +kernel

private theorem geometricRow25 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 25 = true := by decide +kernel

private theorem geometricRow26 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 26 = true := by decide +kernel

private theorem geometricRow27 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 27 = true := by decide +kernel

private theorem geometricRow28 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 28 = true := by decide +kernel

private theorem geometricRow29 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 29 = true := by decide +kernel

private theorem geometricRow30 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 30 = true := by decide +kernel

private theorem geometricRow31 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 31 = true := by decide +kernel

private theorem geometricRow32 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 32 = true := by decide +kernel

private theorem geometricRow33 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 33 = true := by decide +kernel

private theorem geometricRow34 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 34 = true := by decide +kernel

private theorem geometricRow35 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 35 = true := by decide +kernel

private theorem geometricRow36 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 36 = true := by decide +kernel

private theorem geometricRow37 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 37 = true := by decide +kernel

private theorem geometricRow38 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 38 = true := by decide +kernel

private theorem geometricRow39 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 39 = true := by decide +kernel

private theorem geometricRow40 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 40 = true := by decide +kernel

private theorem geometricRow41 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 41 = true := by decide +kernel

private theorem geometricRow42 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 42 = true := by decide +kernel

private theorem geometricRow43 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 43 = true := by decide +kernel

private theorem geometricRow44 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 44 = true := by decide +kernel

private theorem geometricRow45 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 45 = true := by decide +kernel

private theorem geometricRow46 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 46 = true := by decide +kernel

private theorem geometricRow47 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 47 = true := by decide +kernel

private theorem geometricRow48 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 48 = true := by decide +kernel

private theorem geometricRow49 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 49 = true := by decide +kernel

private theorem geometricRow50 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 50 = true := by decide +kernel

private theorem geometricRow51 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 51 = true := by decide +kernel

private theorem geometricRow52 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 52 = true := by decide +kernel

private theorem geometricRow53 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 53 = true := by decide +kernel

private theorem geometricRow54 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 54 = true := by decide +kernel

private theorem geometricRow55 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 55 = true := by decide +kernel

private theorem geometricRow56 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 56 = true := by decide +kernel

private theorem geometricRow57 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 57 = true := by decide +kernel

private theorem geometricRow58 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 58 = true := by decide +kernel

private theorem geometricRow59 : OggCES.IntegerCokernel.rowEq (fullBernoulliMatrix (N:=121) (by decide) (by decide)) Smith121.divisorMatrix 59 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- The entries of the certificate are the signed geometric cusp orders. -/
theorem bernoulliMatrix_eq : fullBernoulliMatrix (N:=121) (by decide) (by decide) = Smith121.divisorMatrix :=
  by
    apply OggCES.IntegerCokernel.eq_of_row_checks
    intro i
    fin_cases i
    · exact geometricRow0
    · exact geometricRow1
    · exact geometricRow2
    · exact geometricRow3
    · exact geometricRow4
    · exact geometricRow5
    · exact geometricRow6
    · exact geometricRow7
    · exact geometricRow8
    · exact geometricRow9
    · exact geometricRow10
    · exact geometricRow11
    · exact geometricRow12
    · exact geometricRow13
    · exact geometricRow14
    · exact geometricRow15
    · exact geometricRow16
    · exact geometricRow17
    · exact geometricRow18
    · exact geometricRow19
    · exact geometricRow20
    · exact geometricRow21
    · exact geometricRow22
    · exact geometricRow23
    · exact geometricRow24
    · exact geometricRow25
    · exact geometricRow26
    · exact geometricRow27
    · exact geometricRow28
    · exact geometricRow29
    · exact geometricRow30
    · exact geometricRow31
    · exact geometricRow32
    · exact geometricRow33
    · exact geometricRow34
    · exact geometricRow35
    · exact geometricRow36
    · exact geometricRow37
    · exact geometricRow38
    · exact geometricRow39
    · exact geometricRow40
    · exact geometricRow41
    · exact geometricRow42
    · exact geometricRow43
    · exact geometricRow44
    · exact geometricRow45
    · exact geometricRow46
    · exact geometricRow47
    · exact geometricRow48
    · exact geometricRow49
    · exact geometricRow50
    · exact geometricRow51
    · exact geometricRow52
    · exact geometricRow53
    · exact geometricRow54
    · exact geometricRow55
    · exact geometricRow56
    · exact geometricRow57
    · exact geometricRow58
    · exact geometricRow59

private def headTail {k : ℕ} (A : Fin (k+1) → Type*) [∀ j, AddCommGroup (A j)] :
    (∀ j, A j) ≃+ A 0 × (∀ j : Fin k, A j.succ) where
  __ := (Fin.consEquiv A).symm
  map_add' _ _ := rfl

/-- Invariant factors of the subgroup of the rational Jacobian represented by
Galois-invariant cuspidal divisors of degree zero. -/
def rationalCuspidalEquiv : rationalCuspidalClasses 121 ≃+ ZMod 11 × ZMod 121 × ZMod 605 × ZMod (5*classNumberFactor) := by
  let E := fullBernoulliMatrixEquiv (N:=121) (by decide) (by decide) (by decide)
  rw [bernoulliMatrix_eq] at E
  refine (E.trans Smith121.integerQuotientEquiv).trans ?_
  let A (i : Fin 4) := ZMod (Smith121.moduli i)
  let tails := (headTail (fun j : Fin 3 ↦ A j.succ)).trans
    ((AddEquiv.refl _).prodCongr ((RingEquiv.piFinTwo (fun j : Fin 2 ↦ A j.succ.succ)).toAddEquiv))
  exact (headTail A).trans ((AddEquiv.refl _).prodCongr tails)

end OggCES.J1.Cuspidal.At121

