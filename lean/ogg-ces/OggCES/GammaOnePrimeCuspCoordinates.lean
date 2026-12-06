import OggCES.GammaOnePrimeDivisorDegree

/-! # Integral coordinates for rational degree-zero cusp divisors of X₁(p) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve
variable (p : ℕ) [Fact p.Prime]

/-- The coefficients at the (p−1)/2 rational cusps. -/
def primeCuspCoordinates : invariantPoleDivisors p →+ (↥(indices p) → ℤ) where
  toFun D i := D.val.val (primeRationalCusp p i)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- For an invariant cuspidal divisor of degree zero, the coefficients at all
rational cusps determine the missing coefficient on the Fricke orbit. -/
theorem primeCuspCoordinates_injective (large : 5 ≤ p) :
    Function.Injective (primeCuspCoordinates p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D zero
  have rational (i : ↥(indices p)) : D.val.val (primeRationalCusp p i) = 0 := congrFun zero i
  have degree := prime_invariant_degree p large D.val.val D.property.1 D.property.2
  rw [show D.val.val.degree = 0 from D.val.property] at degree
  simp only [rational,Finset.sum_const_zero,zero_add] at degree
  have nk : (((p-1)/2 : ℕ):ℤ) ≠ 0 := by omega
  have cusp := (mul_eq_zero.mp degree.symm).resolve_left nk
  apply Subtype.ext
  apply Subtype.ext
  ext v
  change D.val.val v = 0
  by_cases pole : v.ord (geometricJ p) < 0
  · obtain ⟨a,ha⟩ := (primeCuspOfLabel_bijective p large).2 ⟨v,pole⟩
    cases a with
    | inl i =>
      have e : primeRationalCusp p i = v := congrArg Subtype.val ha
      rw [← e]
      exact rational i
    | inr i =>
      have e : primeCyclotomicCusp p (primeLabelUnit p i)⁻¹ = v := congrArg Subtype.val ha
      rw [← e]
      exact (prime_cyclotomic_coefficient p D.val.val D.property.2 _).trans cusp
  · exact D.property.1 v (le_of_not_gt pole)

end OggCES.J1.Cuspidal

