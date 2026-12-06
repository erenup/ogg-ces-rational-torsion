import OggCES.GammaOneTheoremBSeventeenNineteen
import OggCES.GammaOneSmith23Data
import OggCES.WeilTwoFifthMomentBound

/-! # Rational torsion and rational cusp differences on J₁(23) -/

noncomputable section
namespace OggCES.J1.Cuspidal
open ModularCurve AlgebraicCurve GoodReduction OggCES.WeilTwo

namespace At23

theorem bernoulliMatrix_eq : fullBernoulliMatrix (N := 23) (by decide) (by decide) = Smith23.divisorMatrix :=
  OggCES.IntegerCokernel.eq_of_tableEq (by decide +kernel)

/-- The integral cuspidal divisor presentation at level 23 has a single nontrivial invariant factor. -/
def rationalCuspidalEquiv : rationalCuspidalClasses 23 ≃+ ZMod 408991 := by
  let E := fullBernoulliMatrixEquiv (N := 23) (by decide) (by decide) (by decide)
  rw [bernoulliMatrix_eq] at E
  exact (E.trans Smith23.integerQuotientEquiv).trans (AddEquiv.piUnique _)

end At23

private theorem genus_twenty_three : genusFF (AlgebraicClosure ℚ) (x1FunctionFieldBar 23) = 12 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have arithmetic (g : ℕ) (h : 24*g + 276 = 564) : g = 12 := by omega
  exact arithmetic _ (prime_genus_formula 23 (by decide))

/-- The odd order of a cuspidal generator, the genus, and the first five
Frobenius point counts exclude rational 23-primary torsion. -/
theorem twenty_three_primary_at_twenty_three : AddCommGroup.primaryComponent (rationalJOne 23) 23 = ⊥ := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨b, s, pos, card, norm, size, powers, bound⟩ := exists_common_odd_order_spectrum 23 (by decide)
  rw [genus_twenty_three] at card
  have small : b < 9406793 := by
    exact_mod_cast (size.trans_le (five_moment_bound s 12 card norm powers)).trans_lt genus_twelve_bound
  let E := At23.rationalCuspidalEquiv
  let x := E.symm (1 : ZMod 408991)
  have order : addOrderOf (x : rationalJOne 23) = 408991 :=
    (AddSubgroup.addOrderOf_coe x).trans ((E.symm.addOrderOf_eq _).trans (ZMod.addOrderOf_one _))
  have kill : (408991 : ℕ) • (x : rationalJOne 23) = 0 := order ▸ addOrderOf_nsmul_eq_zero _
  have div : 408991 ∣ b := order ▸ bound (x : rationalJOne 23) 408991 (by decide) kill
  apply primary_eq_bot_of_odd_order_bound (by decide : Nat.Prime 23) (by decide) _ bound
  intro dv
  have multi := (by decide : Nat.Coprime 23 408991).mul_dvd_of_dvd_of_dvd dv div
  exact (Nat.le_of_dvd pos multi).not_gt small

theorem theoremB_twenty_three : AddCommGroup.torsion (rationalJOne 23) = rationalCuspDifferences 23 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply (theoremB_iff_level_primary (by decide : 5 ≤ 23)).mpr
  rw [twenty_three_primary_at_twenty_three]
  exact bot_le

/-- The full group of rational torsion points of J₁(23) is cyclic of order 408991. -/
def rationalTorsionTwentyThreeEquiv : AddCommGroup.torsion (rationalJOne 23) ≃+ ZMod 408991 := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [theoremB_twenty_three, ← rationalCuspidalClasses_eq_differences_prime (p := 23) (by decide)]
  exact At23.rationalCuspidalEquiv

end OggCES.J1.Cuspidal
