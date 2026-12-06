import OggCES.DyadicOddLevelTheoremA
import OggCES.PrimeLevelTorsionAssembly
import OggCES.CubicSplitPrimeLevels

/-! # Odd level elliptic parity and the full cuspidal equality for split levels -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CubicDescent CubicCharacter IntegralFourier FourierDivisor

/-- All simple zeros of j−1728 have the same order parity for each rational
function with even orders on the upper half-plane. -/
theorem odd_interior_elliptic_parity {N : ℕ} (np : 0 < N) (odd : Odd N) (f : Functions N)
    (inside : InteriorMultiple 2 f)
    {v w : IsDedekindDomain.HeightOneSpectrum (GlobalTate.affineRing ℚ N np.ne')}
    (hv : openDivisor np.ne' (jMinus1728 N) v = 1) (hw : openDivisor np.ne' (jMinus1728 N) w = 1) :
    Even (openDivisor np.ne' f v - openDivisor np.ne' f w) := by
  obtain ⟨u, h, b, _, unit, fac⟩ := odd_level_interior_decomposition np odd f inside
  have dv : openDivisor np.ne' f = b • openDivisor np.ne' (jMinus1728 N) + 2 • openDivisor np.ne' h := by
    rw [fac, map_add, map_add, unit, zero_add, natCast_zsmul, map_nsmul, map_nsmul]
  refine ⟨openDivisor np.ne' h v - openDivisor np.ne' h w, ?_⟩
  simp only [dv, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, hv, hw, mul_one]
  ring

end OggCES.J0.DyadicCharacter

namespace OggCES.J0.UpstreamModular

/-- The full rational torsion equality at every level whose prime factors
other than three are one modulo three, with arbitrary multiplicities. -/
theorem theoremA_without_inert (N : ℕ) [NeZero N]
    (factors : ∀ q : ℕ, q.Prime → q ∣ N → q ≠ 3 → (q : ZMod 3) = 1) :
    AddCommGroup.torsion (rationalJZero N) = geometricCuspidalPoints N ∧
      geometricCuspidalPoints N = rationalCuspidalPoints N := by
  have odd : Odd N := Nat.not_even_iff_odd.mp fun e ↦ (by decide : ¬ ((2 : ℕ) : ZMod 3) = 1)
    (factors 2 Nat.prime_two e.two_dvd (by decide))
  exact theoremA_of_two_three_factorizations N (DyadicCharacter.dyadic_factorization_odd (NeZero.pos N) odd)
    (CubicDescent.cubic_factorization_without_inert (NeZero.pos N) factors)

end OggCES.J0.UpstreamModular

