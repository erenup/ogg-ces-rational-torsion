import OggCES.GammaOneCongruenceRadicals
import OggCES.GammaOnePrimePowerDescent

/-! # Descent from Euler support on the arithmetic prime-power tower -/

noncomputable section

namespace OggCES.J1.Dilation

open ModularCurve OggCES.J1.Fourier

/-- At a prime-power level, Euler support on the multiples of the level prime gives a
factorization over the two rational function fields. The lower function has divisible
order at every point of the upper half-plane. -/
theorem prime_power_descent_of_supported_pattern {p M ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    [NeZero M] [NeZero (p*M)] (level : p ∣ M) {k : ℕ} (pk : p*M = p^(k+1))
    (cop : p.Coprime ℓ) (f : (x1FunctionField (p*M))ˣ)
    (orders : ∀ v : Cuspidal.GeometricPlace (p*M), 0 ≤ v.ord (Cuspidal.geometricJ (p*M)) →
      (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField (p*M)) f.val))
    (support : ∀ m > 0, ¬ p ∣ m → Fourier.pattern (p*M) ℓ (.ofMul f) m = 0) :
    ∃ g : x1FunctionField M, g ≠ 0 ∧ InteriorOrdersDivisible M ℓ g ∧
      ∃ c : ℚ, c ≠ 0 ∧ ∃ h : x1FunctionField (p*M), h ≠ 0 ∧
        f.val = (c : x1FunctionField (p*M)) * dilationPull (Fact.out : p.Prime).pos g * h^ℓ := by
  apply descent_of_translated_power level pk (Fact.out : ℓ.Prime).pos cop f
    (Cuspidal.interior_orders_of_geometric (p*M) ℓ f.val orders)
  exact (Cuspidal.congruence_radicals_of_pattern (p*M) ℓ p (Fact.out : p.Prime).pos f orders).2 support

end OggCES.J1.Dilation

