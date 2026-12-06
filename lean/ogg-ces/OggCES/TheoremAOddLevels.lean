import OggCES.PrimeLevelTorsionAssembly
import OggCES.CubicShallowPrimaryCriterion
import OggCES.DyadicOddLevelTheoremA

/-! # Theorem A at every odd level, from the paper's single external input (Yoo)

The paper (§1, §3 input list, §15) proves Theorem A prime by prime:
`ℓ ≥ 5` is Theorem l5, `ℓ = 2` at odd levels is Theorem l2O, and `ℓ = 3` is
Theorem l3, which rests on the external theorem of Yoo [Yoo2, Theorem 1.4] at
the levels `L` with `9 ∤ L` that have a prime divisor `≡ 2 mod 3`.

`YooTheorem` below is exactly that external input, stated on the actual
rational torsion of the FLT modular Jacobian.  It is the only hypothesis of
`theoremA_odd_level`; it is a hypothesis, not an `axiom` declaration. -/

noncomputable section
namespace OggCES.J0.UpstreamModular

/-- The paper's input (Yoo) = [Yoo2, Theorem 1.4] at `ℓ = 3`: if `9 ∤ L` and `L`
has a prime divisor `s ≡ 2 mod 3`, the `3`-primary rational torsion of `J₀(L)`
lies in the rational cuspidal divisor class group `C(L)`. -/
def YooTheorem : Prop :=
  ∀ (L : ℕ) [NeZero L], ¬9 ∣ L → (∃ s : ℕ, s.Prime ∧ s ∣ L ∧ (s : ZMod 3) = 2) →
    AddCommGroup.primaryComponent (rationalJZero L) 3 ≤ rationalCuspidalPoints L

/-- Theorem A at every odd level `N`, assuming only (Yoo):
`J₀(N)(ℚ)_tors = C_N(ℚ) = C(N)`. -/
theorem theoremA_odd_level (yoo : YooTheorem) (N : ℕ) [NeZero N] (odd : Odd N) :
    AddCommGroup.torsion (rationalJZero N) = geometricCuspidalPoints N ∧
      geometricCuspidalPoints N = rationalCuspidalPoints N :=
  theoremA_of_two_three_factorizations N
    (DyadicCharacter.dyadic_factorization_odd (NeZero.pos N) odd)
    (cubic_factorization_of_shallow_inert (fun L _ ↦ yoo L) N)

end OggCES.J0.UpstreamModular
