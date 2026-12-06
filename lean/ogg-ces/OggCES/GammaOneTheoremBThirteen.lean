import OggCES.GammaOneTheoremBEleven
import OggCES.GammaOneCuspidalElevenThirteen

/-! # The full rational torsion groups of J₁(11) and J₁(13) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.GoodReduction

/-- At level 13, rational cuspidal classes already have order 19.
A nonzero 13-primary group would force at least 247 fixed classes on the
good fibre at 2, contrary to its genus-two Weil bound. -/
theorem thirteen_primary_at_thirteen : AddCommGroup.primaryComponent (rationalJOne 13) 13 = ⊥ := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨b,pos,bound,parts⟩ := exists_common_weil_bound 13 2 (by decide)
  have genusEq := prime_genus_formula 13 (by decide)
  have genus : genusFF (AlgebraicClosure ℚ) (x1FunctionFieldBar 13) = 2 := by omega
  rw [genus] at bound
  have root : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have small : b ≤ 81 := by
    have h : (1+Real.sqrt 2)^(2*2) ≤ (3:ℝ)^(2*2) :=
      pow_le_pow_left₀ (by positivity) (by linarith only [root]) _
    have lim := bound.trans h
    norm_num at lim
    exact_mod_cast lim
  let C := rationalCuspidalClasses 13
  have ccard : Nat.card C = 19 := (Nat.card_congr At13.rationalCuspidalEquiv.toEquiv).trans (Nat.card_zmod 19)
  have inc : C ≤ AddCommGroup.primaryComponent (rationalJOne 13) 19 := by
    intro x hx
    let z : C := ⟨x,hx⟩
    have k : (19:ℕ) • z = 0 := by rw [← ccard]; exact card_nsmul_eq_zero'
    have inJ : (19:ℕ) • x = 0 :=
      (C.subtype.map_nsmul 19 z).symm.trans ((congrArg C.subtype k).trans C.subtype.map_zero)
    exact ⟨1,by simpa only [pow_one] using inJ⟩
  have nineteen : 19 ∣ b := ccard ▸ (AddSubgroup.card_dvd_of_le inc).trans (parts 19 (by decide) (by decide)).2
  apply primary_eq_bot_of_card_dvd (by decide : Nat.Prime 13) (parts 13 (by decide) (by decide)).2
  intro d
  have multi := (by decide : Nat.Coprime 13 19).mul_dvd_of_dvd_of_dvd d nineteen
  have := Nat.le_of_dvd pos multi
  omega

/-- Every rational torsion point of J₁(13) is a sum of rational cusp differences. -/
theorem theoremB_thirteen : AddCommGroup.torsion (rationalJOne 13) = rationalCuspDifferences 13 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply (theoremB_iff_level_primary (by decide : 5 ≤ 13)).mpr
  rw [thirteen_primary_at_thirteen]
  exact bot_le

/-- The entire rational torsion group at level 11. -/
def rationalTorsionElevenEquiv : AddCommGroup.torsion (rationalJOne 11) ≃+ ZMod 5 := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [theoremB_eleven,← rationalCuspidalClasses_eq_differences_prime (p:=11) (by decide)]
  exact At11.rationalCuspidalEquiv

/-- The entire rational torsion group at level 13. -/
def rationalTorsionThirteenEquiv : AddCommGroup.torsion (rationalJOne 13) ≃+ ZMod 19 := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [theoremB_thirteen,← rationalCuspidalClasses_eq_differences_prime (p:=13) (by decide)]
  exact At13.rationalCuspidalEquiv

end OggCES.J1.Cuspidal

