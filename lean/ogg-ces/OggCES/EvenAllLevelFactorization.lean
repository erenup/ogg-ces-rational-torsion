import OggCES.EvenInductionFour
import OggCES.EvenLevelTwoFactorization

/-! # The two-primary part at every level (paper, Theorem l2four and Corollary l2all)

Every rational function on `X₀(N)` with even open divisor is a modular unit plus twice a
rational function, at every level `N`. Together with the odd primes this gives Theorem A. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open UpperHalfPlane WithZero Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier
  TernaryUnits DyadicCohomology IntegralFourier FourierDivisor CubicDescent LargePrime PadicDisc
open scoped MatrixGroups

/-- Lemma rateig4 without the parity of the orders: a rational eigenfunction at a level
divisible by four is a rational function times a weight-zero eta cube. -/
theorem rational_eigenfunction_four {N k : ℕ} (np : 0 < N) (four : 4 ∣ N) (x : tower) (nx : x ≠ 0)
    (rat : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ x.val = x.val)
    (fixed : x^(2^k) ∈ slashFixed (Gamma0 N)) :
    ∃ F : Functions N, ∀ z : ℍ, -log (towerValuation z (fieldEmbedding N F.toMul.val)) =
      -log (towerValuation z x) := by
  have conj : towerConjugation x = x := Subtype.ext (rat complexConjugation)
  obtain ⟨χ, m, per, kill, ref, cent, lx⟩ :=
    character_of_rational_tower_power (n := 2^k) (by positivity) x nx fixed conj
  obtain ⟨c, w, law⟩ := fourLevel_realization np four m.property χ per kill ref cent
  let v := (etaTwistGenerator np c w).value
  have nv : v ≠ 0 := etaTwistGenerator_ne_zero np c w
  have rs (σ : ℂ ≃+* ℂ) : coefficientEquiv σ v.val = v.val := etaTwistGenerator_fixed np c w σ
  have ls (g : Gamma0 N) : (modularSlash g.val v).val = HahnSeries.C (χ g : ℂ) * v.val := by
    rw [law g]
    exact etaChar_slash_value np c w g
  obtain ⟨f, fac⟩ := rational_eigenquotient np nx nv χ rat rs lx ls
  have xs : x = fieldEmbedding N f.toMul.val * v := by rw [fac, div_mul_cancel₀ _ nv]
  refine ⟨f, fun z ↦ ?_⟩
  rw [xs, map_mul, etaTwistGenerator_valuation, mul_one]

/-- At levels divisible by four, a rational modular function with even interior orders is a
modular unit plus twice a rational function. -/
theorem interior_decomposition_four (nc : NoConstant) {N : ℕ} (np : 0 < N) (four : 4 ∣ N)
    (f : Functions N) (inside : InteriorMultiple 2 f) :
    ∃ (u h : Functions N), openDivisor np.ne' u = 0 ∧ f = u + ((0 : ℕ) : ℤ) • jMinus1728 N + 2 • h := by
  have aux1 : Auxiliary (ℓ := 2) 1 (rationalFourierPattern 2 N f + twistPattern N 0) :=
    fun _ pr pd ↦ (pr.not_dvd_one pd).elim
  obtain ⟨a, wa, pa⟩ := eta_pattern_of_auxiliary_all nc N 1 N (Nat.mul_one N).symm np _
    ⟨f, 0, inside, by simp, rfl⟩ aux1
  let c : ℕ → ℤ := 0 - a
  have wc : ∑ d ∈ N.divisors, c d = 0 := by simp [c, Finset.sum_neg_distrib, wa]
  have zero : twistPattern N (0 : ℕ → ℤ) = 0 := by
    simpa only [sub_self] using twistPattern_sub N (0 : ℕ → ℤ) 0
  have cancel : rationalFourierPattern 2 N f + twistPattern N c = 0 := by
    rw [show c = 0 - a from rfl, twistPattern_sub, zero, pa, zero, add_zero, zero_sub, add_neg_cancel]
  obtain ⟨y, root⟩ := etaTwisted_square_of_zero_pattern np f inside c wc cancel
  have ng := etaTwistedFunction_ne_zero np f c wc
  have ny : y ≠ 0 := fun e ↦ ng (root.symm.trans (by rw [e]; norm_num))
  have rat (σ : ℂ ≃+* ℂ) : coefficientEquiv σ (y.val^2) = y.val^2 := by
    rw [show y.val^2 = (etaTwistedFunction np f c wc).val from congrArg Subtype.val root]
    exact etaTwistedFunction_rational np f c wc σ
  obtain ⟨C, nC, rational⟩ := normalize_rational_square y ny rat
  let A := (constantGenerator C).value
  let x := y/A
  have nx : x ≠ 0 := div_ne_zero ny (tower_constant_ne_zero nC)
  let G := slashFixed (Gamma0 N)
  have const : A ∈ G := fun g _ ↦ constant_mem_levelOne C g trivial
  obtain ⟨u, _, eu⟩ := etaTwistGenerator_rational_eighth np c wc
  have fixed : y^16 ∈ G := by
    rw [show 16 = 2*8 by decide, pow_mul, root, etaTwistedFunction, mul_pow, ← eu]
    exact G.mul_mem (G.pow_mem (rationalFixedEmbedding N f.toMul.val).property 8)
      (rationalFixedEmbedding N u.toMul.val).property
  have xp : x^(2^4) ∈ G := by
    change (y/A)^16 ∈ G
    rw [div_pow]
    exact G.div_mem fixed (G.pow_mem const 16)
  obtain ⟨h, ho⟩ := rational_eigenfunction_four np four x nx rational xp
  have fo (z : ℍ) : -log (towerValuation z (fieldEmbedding N f.toMul.val)) =
      2 * -log (towerValuation z x) := by
    have vo : towerValuation z (fieldEmbedding N f.toMul.val) = (towerValuation z y)^2 := by
      have := congrArg (towerValuation z) root.symm
      rw [etaTwistedFunction, map_mul, etaTwistGenerator_valuation, mul_one, map_pow] at this
      exact this
    simp only [vo, x, A, map_div₀, interior_valuation_constant C nC, div_one, log_pow, nsmul_eq_mul,
      Nat.cast_ofNat, mul_neg]
  obtain ⟨u, hu, fac⟩ := unit_decomposition_of_interior np f h 0 _ fo (fun z ↦ by simp [ho z])
  exact ⟨u, h, hu, fac⟩

/-- Theorem l2four: unit factorization at two at levels divisible by four. -/
theorem dyadic_factorization_four (nc : NoConstant) {N : ℕ} (np : 0 < N) (four : 4 ∣ N) :
    OggCES.UnitFactorization (openDivisor np.ne') 2 := by
  intro f D e
  have div : Allowed (openDivisor np.ne') 2 f := ⟨D, e⟩
  obtain ⟨u, h, hu, fac⟩ := interior_decomposition_four nc np four f (interior_of_open np f div)
  exact remove_elliptic_factor np div hu fac

/-- Corollary l2all: unit factorization at two at every level. -/
theorem dyadic_factorization_all (nc : NoConstant) {N : ℕ} (np : 0 < N) :
    OggCES.UnitFactorization (openDivisor np.ne') 2 := by
  by_cases four : 4 ∣ N
  · exact dyadic_factorization_four nc np four
  · exact dyadic_factorization_not_four np four

end OggCES.J0.DyadicCharacter
