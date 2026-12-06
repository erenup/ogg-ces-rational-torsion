import OggCES.EvenFourRealization
import OggCES.EvenLevelTwoRatEig
import OggCES.EvenInductionTwo

/-! # Rational eigenfunctions at levels divisible by four (paper, Lemma rateig4)

A rational-coefficient tower element whose two-power is `Γ₀(N)`-invariant, `4 ∣ N`, and
whose analytic orders are even is a rational function with even analytic orders times a
weight-zero eta cube. Consequently `RatEig N` holds at every level. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open UpperHalfPlane WithZero Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier
  TernaryUnits DyadicCohomology IntegralFourier FourierDivisor CubicDescent
open scoped MatrixGroups

/-- Paper, Lemma rateig4. -/
theorem ratEig_four {N : ℕ} (four : 4 ∣ N) : RatEig N := by
  intro np x k nx rat fixed even
  have conj : towerConjugation x = x := Subtype.ext (rat complexConjugation)
  obtain ⟨χ, m, per, kill, ref, cent, lx⟩ :=
    character_of_rational_tower_power (n := 2^k) (by positivity) x nx fixed conj
  obtain ⟨c, w, law⟩ := fourLevel_realization np four m.property χ per kill ref cent
  let v := (etaTwistGenerator np c w).value
  have nv : v ≠ 0 := etaTwistGenerator_ne_zero np c w
  have rs (σ : ℂ ≃+* ℂ) : coefficientEquiv σ v.val = v.val := etaTwistGenerator_fixed np c w σ
  have ls (g : Gamma0 N) : (modularSlash g.val v).val = HahnSeries.C (χ g : ℂ) * v.val := by
    rw [law g]
    exact etaChar_slash_value np c w g
  obtain ⟨f, fac⟩ := rational_eigenquotient np nx nv χ rat rs lx ls
  have xs : x = fieldEmbedding N f.toMul.val * v := by rw [fac, div_mul_cancel₀ _ nv]
  refine ⟨c, w, f, fun z ↦ ?_, xs⟩
  have ev := even z
  rw [xs, map_mul, etaTwistGenerator_valuation, mul_one] at ev
  exact ev

/-- `RatEig` at every level. -/
theorem ratEig_all {N : ℕ} (np : 0 < N) : RatEig N := by
  by_cases h : 4 ∣ N
  · exact ratEig_four h
  · exact ratEig_of_not_four np h

end OggCES.J0.DyadicCharacter
