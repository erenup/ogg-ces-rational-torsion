import OggCES.CubicInertLevelInduction
import OggCES.CubicInertTotient
import OggCES.CubicTwoThreePrimary

/-! # The base level in the cubic induction when every prime of K is inert -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime

/-- In the paper's inert-prime family the complete induction in the exponent of
three uses only the factorization of interior functions at 3K, for K > 1.
For K = 1 the level-nine genus-zero calculation supplies the base case. -/
theorem inert_factorization_of_base {K : ℕ} (kp : 0 < K)
    (inert : ∀ q : ℕ, q.Prime → q ∣ K → (q:ZMod 3) = 2)
    (lower : 1 < K → ∀ y : Functions (3*K), InteriorMultiple 3 y →
      Splits (openDivisor (by positivity : 0 < 3*K).ne') 3 y)
    (k : ℕ) {N : ℕ} (np : 0 < N) (shape : N = 3^(k+2)*K) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  by_cases unit : K = 1
  · subst K
    subst N
    exact cubic_factorization_two_three_all 0 (k+2)
  obtain ⟨s,sp,div⟩ := Nat.exists_prime_and_dvd unit
  obtain ⟨cop,tame⟩ := inert_totient inert
  exact cubic_factorization_from_three kp cop tame sp.pos div (inert s sp div) (lower (by omega)) k np shape

end OggCES.J0.CubicDescent
