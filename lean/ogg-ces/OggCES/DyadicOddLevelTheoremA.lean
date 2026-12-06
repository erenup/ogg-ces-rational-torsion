import OggCES.DyadicTwistedPatternInduction
import OggCES.DyadicZeroTwistedSquare
import OggCES.RationalTowerSquareNormalization
import OggCES.DyadicInteriorUnitDecomposition
import OggCES.DyadicRationalEigenfunction
import OggCES.PrimaryFromOpenFactorization

/-! # The two-primary part of Theorem A at all positive odd levels -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open UpperHalfPlane WithZero CongruenceSubgroup CongruenceFourier CubicCharacter CubicDescent
  IntegralFourier FourierDivisor PadicDisc LargePrime

/-- At odd level every rational modular function with even interior orders
is a modular unit times a power of j−1728 times a rational square. -/
theorem odd_level_interior_decomposition {N : ℕ} (np : 0 < N) (odd : Odd N) (f : Functions N)
    (inside : InteriorMultiple 2 f) :
    ∃ (u h : Functions N) (b : ℕ), b ≤ 1 ∧ openDivisor np.ne' u = 0 ∧
      f = u + (b : ℤ) • jMinus1728 N + 2 • h := by
  have zero : twistPattern N (0 : ℕ → ℤ) = 0 := by
    simpa only [sub_self] using twistPattern_sub N (0 : ℕ → ℤ) 0
  obtain ⟨a, wa, pa⟩ := odd_twisted_pattern_realized np odd f inside 0 (by simp)
  let c : ℕ → ℤ := 0-a
  have wc : ∑ d ∈ N.divisors, c d = 0 := by simp [c, Finset.sum_neg_distrib, wa]
  have cancel : rationalFourierPattern 2 N f + twistPattern N c = 0 := by
    rw [show c = 0-a from rfl, twistPattern_sub, zero, pa, zero, add_zero, zero_sub, add_neg_cancel]
  obtain ⟨y, root⟩ := tower_square_of_twisted_pattern_zero np odd f inside c wc cancel
  have ng := twisted_value_ne_zero np odd f c wc
  have ny : y ≠ 0 := fun e ↦ ng (root.symm.trans (by rw [e]; norm_num))
  have rat (σ : ℂ ≃+* ℂ) : coefficientEquiv σ (y.val^2) = y.val^2 := by
    rw [show y.val^2 = (twistedValue np odd f c wc).val from congrArg Subtype.val root]
    exact rational_coefficients_of_galois_fixed (DyadicCohomology.twisted_value_galois np odd f c wc) σ
  obtain ⟨C, nC, rational⟩ := normalize_rational_square y ny rat
  let A := (constantGenerator C).value
  let x := y/A
  have nx : x ≠ 0 := div_ne_zero ny (tower_constant_ne_zero nC)
  let G := slashFixed (Gamma0 N)
  have const : A ∈ G := fun g _ ↦ constant_mem_levelOne C g trivial
  obtain ⟨v, _, ev⟩ := twist_eighth_tower_unit np odd c wc
  have fixed : y^16 ∈ G := by
    rw [show 16 = 2*8 by decide, pow_mul, root, twistedValue, mul_pow, ← ev]
    exact G.mul_mem (G.pow_mem (rationalFixedEmbedding N f.toMul.val).property 8)
      (rationalFixedEmbedding N v.toMul.val).property
  have xp : x^(2^4) ∈ G := by
    change (y/A)^16 ∈ G
    rw [div_pow]
    exact G.div_mem fixed (G.pow_mem const 16)
  obtain ⟨_, _, b, h, hb, _, ho⟩ := dyadic_rational_eigenfunction np odd x nx rational xp
  have fo (z : ℍ) : -log (towerValuation z (fieldEmbedding N f.toMul.val)) = 2 * -log (towerValuation z x) := by
    have vo : towerValuation z (fieldEmbedding N f.toMul.val) = (towerValuation z y)^2 := by
      simpa only [twistedValue, map_mul, twistGenerator_valuation, mul_one, map_pow] using congrArg (towerValuation z) root.symm
    simp only [vo, x, A, map_div₀, interior_valuation_constant C nC, div_one, log_pow, nsmul_eq_mul,
      Nat.cast_ofNat, mul_neg]
  obtain ⟨u, hu, fac⟩ := unit_decomposition_of_interior np f h b _ fo ho
  exact ⟨u, h, b, hb, hu, fac⟩

theorem dyadic_factorization_odd {N : ℕ} (np : 0 < N) (odd : Odd N) :
    OggCES.UnitFactorization (openDivisor np.ne') 2 := by
  intro f D e
  have div : Allowed (openDivisor np.ne') 2 f := ⟨D, e⟩
  obtain ⟨u, h, b, _, hu, fac⟩ := odd_level_interior_decomposition np odd f (interior_of_open np f div)
  exact remove_elliptic_factor np div hu fac

end OggCES.J0.DyadicCharacter

namespace OggCES.J0.UpstreamModular

/-- The actual rational two-primary torsion and the two cuspidal subgroups
have identical two-primary parts for every positive odd level. -/
theorem two_primary_odd_level (N : ℕ) [NeZero N] (odd : Odd N) :
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J 2
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P :=
  primary_equalities_of_open_factorization Nat.prime_two (DyadicCharacter.dyadic_factorization_odd (NeZero.pos N) odd)

end OggCES.J0.UpstreamModular

