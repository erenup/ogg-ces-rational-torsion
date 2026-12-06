import OggCES.CubicShallowAllLevels
import OggCES.TheoremAAllLevels
import OggCES.GammaOneTheoremBAllPrimeLevels
import OggCES.GammaOnePrimePowerAwayPrimary

/-! # Rational torsion of modular Jacobians

The general Γ₀ theorem uses the proved shallow cubic input below. The
Γ₁ conclusions in the imported files are `theoremB_all_prime_levels`,
`prime_power_primary_cuspidal_and_saturation` and
`prime_power_affine_factorization_away`.
-/

noncomputable section
namespace OggCES.J0.UpstreamModular
open FourierDivisor IntegralFourier

/-- The shallow three-primary input used in the manuscript is a theorem. -/
theorem shallow_three_primary_cuspidal : YooTheorem := by
  intro N inst depth _
  exact (open_factorization_iff_primary Nat.prime_three).mp
    (CubicDescent.cubic_factorization_all_shallow N (NeZero.pos N) depth)

/-- **Theorem A** on the actual rational Jacobian of X₀(N), for every
positive level and the full torsion subgroup. -/
theorem theoremA_all_levels (N : ℕ) [NeZero N] :
    AddCommGroup.torsion (rationalJZero N)=geometricCuspidalPoints N ∧
      geometricCuspidalPoints N=rationalCuspidalPoints N :=
  theoremA shallow_three_primary_cuspidal N

/-- **Theorem C(i), (ii), (iii)**. At each positive level the open-divisor
factorization holds for every prime, including three at all shallow levels. -/
theorem gammaZero_open_factorization_all_primes (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] :
    OggCES.UnitFactorization (openDivisor (NeZero.ne N)) ℓ := by
  by_cases three : ℓ=3
  · subst ℓ
    exact cubic_factorization_of_shallow_inert (fun L _ => shallow_three_primary_cuspidal L) N
  · exact open_factorization_away_three three N

/-- Multiplicative statement in the rational modular function field.
The rational constant is absorbed in the rational modular unit u. -/
theorem gammaZero_rational_function_factorization (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime]
    (F : (jField N)ˣ) (allow : LargePrime.Allowed (openDivisor (NeZero.ne N)) ℓ (Additive.ofMul F)) :
    ∃ u h : (jField N)ˣ, openDivisor (NeZero.ne N) (Additive.ofMul u)=0 ∧ F=u*h^ℓ := by
  obtain ⟨D,df⟩ := allow
  obtain ⟨u,h,du,fac⟩ := gammaZero_open_factorization_all_primes N ℓ (Additive.ofMul F) D df
  exact ⟨u.toMul,h.toMul,du,congrArg Additive.toMul fac⟩

end OggCES.J0.UpstreamModular

