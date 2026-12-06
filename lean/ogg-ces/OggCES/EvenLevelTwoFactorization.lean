import OggCES.EvenInductionTwo
import OggCES.TheoremAOddLevels

/-! # Theorem l2M: the two-primary part at levels `N ≡ 2 mod 4`

For `N = 2M`, `M` odd, every rational function on `X₀(N)` with even open divisor is a
rational modular unit times a rational square (paper, Theorem l2M). Together with the
odd levels this gives the factorization at every level not divisible by four, hence
Theorem A at those levels with (Yoo) as the only external input. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open UpperHalfPlane WithZero Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier
  TernaryUnits DyadicCohomology IntegralFourier FourierDivisor CubicDescent LargePrime PadicDisc
open scoped MatrixGroups

/-- The realization step of Lemma rateig2M, keeping the elliptic factor `γ₃ᵇ`. -/
theorem rational_eigenfunction_level_two_odd {M k : ℕ} (Mp : 0 < M) (oddM : Odd M) (x : tower)
    (nx : x ≠ 0) (rat : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ x.val = x.val)
    (fixed : x^(2^k) ∈ slashFixed (Gamma0 (2*M))) :
    ∃ (b : ℕ) (F : Functions (2*M)), b ≤ 1 ∧
      ∀ z : ℍ, -log (towerValuation z (fieldEmbedding (2*M) F.toMul.val)) =
        -log (towerValuation z x) - (if analyticJ z = 1728 then (b:ℤ) else 0) := by
  have np : 0 < 2*M := by omega
  have conj : towerConjugation x = x := Subtype.ext (rat complexConjugation)
  obtain ⟨χ, m, per, kill, ref, cent, lx⟩ :=
    character_of_rational_tower_power (n := 2^k) (by positivity) x nx fixed conj
  obtain ⟨b, c, w, hb, law⟩ := levelTwoOdd_realization Mp oddM m.property χ per kill ref cent
  let v := (etaTwistGenerator np c w).value
  have nv : v ≠ 0 := etaTwistGenerator_ne_zero np c w
  let s := gammaThreeTower^b * v
  have ns : s ≠ 0 := mul_ne_zero (pow_ne_zero b gammaThreeTower_nonzero) nv
  have rs (σ : ℂ ≃+* ℂ) : coefficientEquiv σ s.val = s.val := by
    change coefficientEquiv σ (gammaThreeTower.val^b * v.val) = gammaThreeTower.val^b * v.val
    rw [map_mul, map_pow, gammaThreeTower_rational, etaTwistGenerator_fixed]
  have ls (g : Gamma0 (2*M)) : (modularSlash g.val s).val = HahnSeries.C (χ g : ℂ) * s.val := by
    have cp (y : tower) (n : ℕ) : (y^n).val = y.val^n := rfl
    have hv : (modularSlash g.val v).val = HahnSeries.C (etaChar c w g : ℂ) * v.val :=
      etaChar_slash_value np c w g
    rw [law g]
    change (modularSlash g.val (gammaThreeTower^b * v)).val = _ * (gammaThreeTower^b * v).val
    rw [map_mul, map_pow, gammaThreeTower_transform, Subfield.coe_mul, cp, Subfield.coe_mul, hv,
      sign_tower_value]
    simp only [Subfield.coe_mul, cp, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    ring
  obtain ⟨f, fac⟩ := rational_eigenquotient np nx ns χ rat rs lx ls
  have xs : x = fieldEmbedding (2*M) f.toMul.val * s := by rw [fac, div_mul_cancel₀ _ ns]
  have nfE : fieldEmbedding (2*M) f.toMul.val ≠ 0 := (map_ne_zero _).mpr f.toMul.ne_zero
  refine ⟨b, f, hb, fun z ↦ ?_⟩
  have vs : towerValuation z s = towerValuation z gammaThreeTower ^ b := by
    rw [map_mul, map_pow, etaTwistGenerator_valuation, mul_one]
  have hγ : -log (towerValuation z gammaThreeTower ^ b) = if analyticJ z = 1728 then (b:ℤ) else 0 := by
    rw [log_pow, nsmul_eq_mul, ← mul_neg, gammaThreeTower_order]
    split <;> simp
  rw [xs, map_mul, log_mul ((map_ne_zero _).mpr nfE) ((map_ne_zero _).mpr ns), vs, neg_add, hγ]
  abel

/-- At level `2M`, `M` odd, every rational modular function with even interior orders is a
modular unit times a power of `j - 1728` times a rational square. -/
theorem level_two_odd_interior_decomposition {M : ℕ} (Mp : 0 < M) (oddM : Odd M) (f : Functions (2*M))
    (inside : InteriorMultiple 2 f) :
    ∃ (u h : Functions (2*M)) (b : ℕ), b ≤ 1 ∧ openDivisor (show 2*M ≠ 0 by omega) u = 0 ∧
      f = u + (b : ℤ) • jMinus1728 (2*M) + 2 • h := by
  have np : 0 < 2*M := by omega
  have no4 : ¬ 4 ∣ 2*M := by obtain ⟨t, ht⟩ := oddM; omega
  obtain ⟨a, wa, pa⟩ := twisted_pattern_realized_not_four np no4 f inside 0 (by simp)
  let c : ℕ → ℤ := 0 - a
  have wc : ∑ d ∈ (2*M).divisors, c d = 0 := by simp [c, Finset.sum_neg_distrib, wa]
  have zero : twistPattern (2*M) (0 : ℕ → ℤ) = 0 := by
    simpa only [sub_self] using twistPattern_sub (2*M) (0 : ℕ → ℤ) 0
  have cancel : rationalFourierPattern 2 (2*M) f + twistPattern (2*M) c = 0 := by
    rw [show c = 0 - a from rfl, twistPattern_sub, zero, pa, zero, add_zero, zero_sub, add_neg_cancel]
  obtain ⟨y, root⟩ := etaTwisted_square_of_zero_pattern np f inside c wc cancel
  have ng := etaTwistedFunction_ne_zero np f c wc
  have ny : y ≠ 0 := fun e ↦ ng (root.symm.trans (by rw [e]; norm_num))
  have rat (σ : ℂ ≃+* ℂ) : coefficientEquiv σ (y.val^2) = y.val^2 := by
    rw [show y.val^2 = (etaTwistedFunction np f c wc).val from congrArg Subtype.val root]
    change coefficientEquiv σ ((fieldEmbedding (2*M) f.toMul.val).val * (etaTwistGenerator np c wc).value.val) = _
    rw [map_mul, fieldEmbedding_rational np, etaTwistGenerator_fixed]
    rfl
  obtain ⟨C, nC, rational⟩ := normalize_rational_square y ny rat
  let A := (constantGenerator C).value
  let x := y/A
  have nx : x ≠ 0 := div_ne_zero ny (tower_constant_ne_zero nC)
  let G := slashFixed (Gamma0 (2*M))
  have const : A ∈ G := fun g _ ↦ constant_mem_levelOne C g trivial
  obtain ⟨u, _, eu⟩ := etaTwistGenerator_rational_eighth np c wc
  have fixed : y^16 ∈ G := by
    rw [show 16 = 2*8 by decide, pow_mul, root, etaTwistedFunction, mul_pow, ← eu]
    exact G.mul_mem (G.pow_mem (rationalFixedEmbedding (2*M) f.toMul.val).property 8)
      (rationalFixedEmbedding (2*M) u.toMul.val).property
  have xp : x^(2^4) ∈ G := by
    change (y/A)^16 ∈ G
    rw [div_pow]
    exact G.div_mem fixed (G.pow_mem const 16)
  obtain ⟨b, h, hb, ho⟩ := rational_eigenfunction_level_two_odd Mp oddM x nx rational xp
  have fo (z : ℍ) : -log (towerValuation z (fieldEmbedding (2*M) f.toMul.val)) =
      2 * -log (towerValuation z x) := by
    have vo : towerValuation z (fieldEmbedding (2*M) f.toMul.val) = (towerValuation z y)^2 := by
      have := congrArg (towerValuation z) root.symm
      rw [etaTwistedFunction, map_mul, etaTwistGenerator_valuation, mul_one, map_pow] at this
      exact this
    simp only [vo, x, A, map_div₀, interior_valuation_constant C nC, div_one, log_pow, nsmul_eq_mul,
      Nat.cast_ofNat, mul_neg]
  obtain ⟨u, hu, fac⟩ := unit_decomposition_of_interior np f h b _ fo ho
  exact ⟨u, h, b, hb, hu, fac⟩

/-- Theorem l2M: unit factorization at level `2M`, `M` odd. -/
theorem dyadic_factorization_two_odd {M : ℕ} (Mp : 0 < M) (oddM : Odd M) :
    OggCES.UnitFactorization (openDivisor (show 2*M ≠ 0 by omega)) 2 := by
  have np : 0 < 2*M := by omega
  intro f D e
  have div : Allowed (openDivisor (show 2*M ≠ 0 by omega)) 2 f := ⟨D, e⟩
  obtain ⟨u, h, b, _, hu, fac⟩ := level_two_odd_interior_decomposition Mp oddM f (interior_of_open np f div)
  exact remove_elliptic_factor np div hu fac

/-- Unit factorization at two at every level not divisible by four. -/
theorem dyadic_factorization_not_four {N : ℕ} (np : 0 < N) (no4 : ¬ 4 ∣ N) :
    OggCES.UnitFactorization (openDivisor np.ne') 2 := by
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | odd
  · have kodd : Odd k := by
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ok
      · exact absurd ⟨j, by omega⟩ no4
      · exact ok
    obtain rfl : N = 2*k := by omega
    exact dyadic_factorization_two_odd (by omega) kodd
  · exact dyadic_factorization_odd np odd

end OggCES.J0.DyadicCharacter

namespace OggCES.J0.UpstreamModular

/-- Theorem A at every level not divisible by four, assuming only (Yoo):
`J₀(N)(ℚ)_tors = C_N(ℚ) = C(N)`. -/
theorem theoremA_not_four (yoo : YooTheorem) (N : ℕ) [NeZero N] (no4 : ¬ 4 ∣ N) :
    AddCommGroup.torsion (rationalJZero N) = geometricCuspidalPoints N ∧
      geometricCuspidalPoints N = rationalCuspidalPoints N :=
  theoremA_of_two_three_factorizations N
    (DyadicCharacter.dyadic_factorization_not_four (NeZero.pos N) no4)
    (cubic_factorization_of_shallow_inert (fun L _ ↦ yoo L) N)

end OggCES.J0.UpstreamModular
