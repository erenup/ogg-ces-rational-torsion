import OggCES.EtaPairCoordinates
import OggCES.CuspDegree

/-! # Cusp orders of the eighth power of the level-nine eta quotient -/

noncomputable section
namespace OggCES.J0.CubicDescent
open ModularForm UpperHalfPlane Function TernaryUnits Matrix
open scoped MatrixGroups

/-- The analytic eta quotient t₉ from the depleted descent lemma. -/
def etaNine (z : ℍ) : ℂ := (eta (z : ℂ) / eta (9 * (z : ℂ)))^3

private theorem divisors_nine : (9 : ℕ).divisors = {1, 3, 9} := by decide

theorem etaNine_eighth (z : ℍ) :
    etaNine z ^ 8 = etaProduct 9 (fun k ↦ 24 * pair 1 9 k) z := by
  have h := pair_product (N := 9) (d := 1) (e := 9) (by decide) (by decide) 24 z
  rw [h]
  simp [etaNine, ← pow_mul]

private theorem eighth_order (g : SL(2, ℤ)) :
    let c := (cuspLevelDivisor 9 (by decide) g).val
    etaCuspOrder (gammaZeroCuspWidth 9 g) 9 (pair 1 9) g =
      if c = 1 then (8 : ℤ) else if c = 9 then -8 else 0 := by
  let c := (cuspLevelDivisor 9 (by decide) g).val
  have hc := (cuspLevelDivisor 9 (by decide) g).property
  change c ∈ (9 : ℕ).divisors at hc
  rw [divisors_nine] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rw [etaCuspOrder_eq_denominator 9 (by decide) g (pair 1 9)]
  change etaCuspOrder (gammaZeroCuspWidth 9 (denominatorCusp c)) 9 (pair 1 9) (denominatorCusp c) =
    if c = 1 then _ else if c = 9 then _ else _
  rcases hc with h | h | h <;> rw [h] <;> decide

/-- In the least-width parameter at every cusp, the discriminant quotient t₉⁸ has order
8 at denominator 1, −8 at denominator 9 and zero at denominator 3. -/
theorem etaNine_eighth_cusp (g : SL(2, ℤ)) :
    let F := cuspFunction (gammaZeroCuspWidth 9 g) (fun z : ℍ ↦ etaNine (g • z)^8)
    let c := (cuspLevelDivisor 9 (by decide) g).val
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 =
      ((if c = 1 then (8 : ℤ) else if c = 9 then -8 else 0) : WithTop ℤ) := by
  simp_rw [etaNine_eighth]
  obtain ⟨mer, ord⟩ := etaProduct_order_at_gammaZero_cusp 9 (by decide) g (pair 1 9)
    (pair_sum (by decide) (by decide))
  refine ⟨mer, ord.trans ?_⟩
  rw [eighth_order g]
  by_cases h₁ : (cuspLevelDivisor 9 (by decide) g).val = 1 <;>
    by_cases h₉ : (cuspLevelDivisor 9 (by decide) g).val = 9 <;> simp [h₁, h₉]

end OggCES.J0.CubicDescent

