import OggCES.DyadicLowerEigenOrders
import OggCES.DyadicTwistSquareComparison

/-! # The rational eigenfactor and the conclusion of Lemma D2 -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open CongruenceFourier CongruenceSubgroup CubicCharacter CubicDescent DyadicCharacter
  IntegralFourier PadicDisc

/-- A rational-coefficient choice of the lower geometric eigenfactor gives the
actual lower-level rational function, its even analytic orders, its eta twist,
and the full binary Euler-pattern identity. -/
theorem twisted_descent_of_rational_eigenfactor {r M : ℕ} (rp : 0 < r) (orr : Odd r)
    (mp : 0 < M) (odd : Odd M) (f : Functions (r*M)) (inside : InteriorMultiple 2 f)
    (c : ℕ → ℤ) (w : ∑ d ∈ (r*M).divisors, c d = 0) {v k : tower} (nv : v ≠ 0) (nk : k ≠ 0)
    (θ : Gamma0 M →* Mu)
    (fac : twistedValue (Nat.mul_pos rp mp) (orr.mul odd) f c w = towerMultiply rp v * k^2)
    (law : ∀ g : Gamma0 M, modularGroupAction g.val v = (towerMu (θ g)).val * v)
    (rat : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ v.val = v.val) :
    ∃ (e : ℕ → ℤ) (we : ∑ d ∈ M.divisors, e d = 0) (h : Functions M), InteriorMultiple 2 h ∧
      twistedValue (Nat.mul_pos rp mp) (orr.mul odd) f c w = towerMultiply rp (twistedValue mp odd h e we) * k^2 ∧
      rationalFourierPattern 2 (r*M) f + twistPattern (r*M) c =
        patternB r (rationalFourierPattern 2 M h + twistPattern M e) := by
  obtain ⟨j, fixed⟩ := dyadic_eigen_power_fixed nv θ law
  have even := lower_eigen_even_orders rp (Nat.mul_pos rp mp) (orr.mul odd) f inside c w nv nk fac
  obtain ⟨e, we, h, ih, shape⟩ := even_dyadic_eigenfunction_is_eta_twist mp odd v nv rat fixed even
  change v = twistedValue mp odd h e we at shape
  rw [shape] at fac
  exact ⟨e, we, h, ih, fac, twisted_dilation_pattern_of_square rp orr mp odd f h c e w we fac⟩

end OggCES.J0.DyadicCohomology

