import OggCES.EvenNoConstant
import OggCES.TheoremAOddLevels

/-! # Theorem A at every level

`J₀(N)(ℚ)_tors = C_N(ℚ) = C(N)` for every `N ≥ 1`, with the result of Yoo
(`YooTheorem`, paper [Yoo2, Thm 1.4]) as the only external input. The two-primary part is
Corollary l2all (`dyadic_factorization_all`, with Lemma noconst), the three-primary part is
Theorem l3 (`cubic_factorization_of_shallow_inert`, using Yoo), and the primes `ℓ ≥ 5` are
Theorem l5. -/

namespace OggCES.J0.UpstreamModular

/-- **Theorem A.** For every `N ≥ 1`, assuming (Yoo):
`J₀(N)(ℚ)_tors = C_N(ℚ)` and `C_N(ℚ) = C(N)`. -/
theorem theoremA (yoo : YooTheorem) (N : ℕ) [NeZero N] :
    AddCommGroup.torsion (rationalJZero N) = geometricCuspidalPoints N ∧
      geometricCuspidalPoints N = rationalCuspidalPoints N :=
  theoremA_of_two_three_factorizations N
    (DyadicCharacter.dyadic_factorization_all DyadicCharacter.no_constant (NeZero.pos N))
    (cubic_factorization_of_shallow_inert (fun L _ ↦ yoo L) N)

end OggCES.J0.UpstreamModular
