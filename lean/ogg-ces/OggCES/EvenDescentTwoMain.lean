import OggCES.EvenDescentTwo

/-! # Lemma N2: descent along `z ↦ 2z` from level `2L`, `L` odd -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix UpperHalfPlane WithZero ModularGroup CongruenceFourier CongruenceSubgroup CubicCharacter
  CubicDescent DyadicCohomology IntegralFourier FourierDivisor PadicDisc ParabolicNorm
open scoped MatrixGroups

private theorem exceptional_factor {L : ℕ} (oddL : Odd L) (cop : Nat.Coprime 2 L) :
    exceptional cop * (T * (lowerGenerator L : SL(2,ℤ)))⁻¹ ∈ descentSubgroup L 2 := by
  refine ⟨(Gamma0 L).mul_mem (exceptional_mem cop) ((Gamma0 L).inv_mem
    ((Gamma0 L).mul_mem (translation L).property (lowerGenerator L).property)), ?_⟩
  have key : exceptional cop * (T * (lowerGenerator L : SL(2,ℤ)))⁻¹ =
      (T * (lowerGenerator L : SL(2,ℤ)) * AtkinLehner.matrix cop)⁻¹ := by
    simp [exceptional, _root_.mul_inv_rev, mul_assoc]
  rw [key]
  change ((((T * (lowerGenerator L : SL(2,ℤ)) * AtkinLehner.matrix cop)⁻¹ : SL(2,ℤ)) 0 1 : ℤ) : ZMod 2) = 0
  rw [SpecialLinearGroup.SL2_inv_expl]
  have hl : ((lowerGenerator L : Gamma0 L) : SL(2,ℤ)).val = !![1, 0; (L:ℤ), 1] := by
    change !![1, 0; (L:ℤ) * Multiplicative.toAdd (Multiplicative.ofAdd (1:ℤ)), 1] = _
    simp
  have hm : (AtkinLehner.matrix cop).val =
      !![AtkinLehner.bezoutRight cop, AtkinLehner.bezoutLeft cop; (L:ℤ), 2] := rfl
  have hL : ((L:ℕ) : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := oddL
    push_cast
    rw [show (2:ZMod 2) = 0 by decide]
    ring
  simp only [Matrix.SpecialLinearGroup.coe_mul, hl, hm, ModularGroup.coe_T]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hL, show (2:ZMod 2) = 0 by decide, show (1 + 1 : ZMod 2) = 0 by decide]
  ring

/-- Paper, Lemma N2, for twisted functions. -/
theorem dyadic_descent_two {L : ℕ} (lp : 0 < L) (oddL : Odd L) (f : Functions (2*L))
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ (2*L).divisors, c d = 0)
    (support : ∀ n, ¬ 2 ∣ n → (rationalFourierPattern 2 (2*L) f + twistPattern (2*L) c) n = 0) :
    ∃ (e : ℕ → ℤ) (_ : ∑ d ∈ L.divisors, e d = 0) (h : Functions L), InteriorMultiple 2 h ∧
      rationalFourierPattern 2 (2*L) f + twistPattern (2*L) c =
        patternB 2 (rationalFourierPattern 2 L h + twistPattern L e) := by
  have np : 0 < 2*L := by omega
  let a := etaTwistedFunction np f c w
  have na : a ≠ 0 := etaTwistedFunction_ne_zero np f c w
  let X := towerDivide two_pos a
  have nX : X ≠ 0 := (map_ne_zero _).mpr na
  -- the translation `T`
  have hT : SquareClass X T := by
    have n4 : 0 < 2*(2*L) := by omega
    obtain ⟨insideR, eqR, patR⟩ := twisted_raise np n4 (dvd_mul_left (2*L) 2) f inside c w
    obtain ⟨y, hy⟩ := twisted_translation_square_two np (dvd_mul_right 2 L) _ insideR _
      (extendExponent_weight n4 (dvd_mul_left (2*L) 2) w) (fun n hn ↦ by rw [patR]; exact support n hn)
    rw [eqR] at hy
    exact ⟨y, by rw [hy, div_mul_cancel₀ _ nX]⟩
  -- the group `Γ₀(L) ∩ Γ⁰(2)` acts by roots of unity
  have hD : ∀ g ∈ descentSubgroup L 2, SquareClass X g := by
    intro g hg
    obtain ⟨G, hG, rel⟩ := (mem_descentSubgroup_iff_lift two_ne_zero g).mp hg
    obtain ⟨b, hb⟩ := mu_has_roots (etaDyadicScalar c w ⟨G, hG⟩) 2 (by decide)
    refine ⟨(towerMu b).val, ?_⟩
    have slash := etaTwistedFunction_slash np f c w ⟨G, hG⟩
    change modularSlash g (towerDivide two_pos a) = _
    rw [← divide_slash two_pos rel a]
    change towerDivide two_pos (modularSlash (⟨G, hG⟩ : Gamma0 (2*L)).val a) = _
    rw [slash, map_mul, towerDivide_constant, ← Units.val_pow_eq_pow_val, ← map_pow, hb]
  have cop : Nat.Coprime 2 L := Nat.coprime_two_left.mpr oddL
  have hlow : (lowerGenerator L : SL(2,ℤ)) ∈ descentSubgroup L 2 := by
    refine ⟨(lowerGenerator L).property, ?_⟩
    change ((!![1, 0; (L:ℤ) * Multiplicative.toAdd (Multiplicative.ofAdd (1:ℤ)), 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ZMod 2) = 0
    simp
  have hE : SquareClass X (exceptional cop) := by
    have e : exceptional cop = (exceptional cop * (T * (lowerGenerator L : SL(2,ℤ)))⁻¹) *
        (T * (lowerGenerator L : SL(2,ℤ))) := by group
    rw [e]
    exact (hD _ (exceptional_factor oddL cop)).mul (hT.mul (hD _ hlow))
  have hRep : ∀ i : Option (ZMod 2), SquareClass X (representative cop i) := by
    rintro (_ | j)
    · exact hE
    · change SquareClass X (T ^ (j.val : ℤ))
      have hj : j.val < 2 := ZMod.val_lt j
      interval_cases h : j.val
      · simpa using SquareClass.one X
      · simpa using hT
  choose s hs using hRep
  let n := ∏ i : Option (ZMod 2), modularSlash (representative cop i) X
  have hn : n = (∏ i, s i)^2 * X^3 := by
    change ∏ i, modularSlash (representative cop i) X = _
    rw [Finset.prod_congr rfl (fun i _ ↦ hs i), Finset.prod_mul_distrib, Finset.prod_pow,
      Finset.prod_const, Finset.card_univ]
    simp
  have nS : ∏ i, s i ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ hi
    have := hs i
    rw [hi, zero_pow two_ne_zero, zero_mul] at this
    exact nX ((map_eq_zero (modularSlash _)).mp this)
  have nn : n ≠ 0 := by rw [hn]; exact mul_ne_zero (pow_ne_zero _ nS) (pow_ne_zero _ nX)
  let Q := (X * ∏ i, s i)⁻¹
  have hXn : X = n * Q^2 := by
    rw [hn, inv_pow, eq_comm, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (mul_ne_zero nX nS))]
    ring
  -- `n⁸` is the field norm of `g⁸`
  obtain ⟨u, _, hu⟩ := etaTwistGenerator_rational_eighth np c w
  let G : Functions (2*L) := 8 • f + u
  have hG : fieldEmbedding (2*L) G.toMul.val = a^8 := by
    rw [show G = 8 • f + u from rfl, toMul_add, toMul_nsmul, Units.val_mul, Units.val_pow_eq_pow_val,
      map_mul, map_pow, hu]
    change _ = (fieldEmbedding (2*L) f.toMul.val * (etaTwistGenerator np c w).value)^8
    rw [mul_pow]
  have n8 : n^8 = fieldEmbedding L (fieldNorm lp (Fact.out : Nat.Prime 2) G).toMul.val := by
    rw [norm_of_branches_two lp cop G, hG, map_pow]
    change (∏ i, modularSlash (representative cop i) X)^8 = _
    rw [← Finset.prod_pow]
    simp only [map_pow]
    rfl
  -- normalize the leading coefficient
  have ratn8 : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ (n^(2^3)).val = (n^(2^3)).val := by
    intro σ
    rw [show (2:ℕ)^3 = 8 by norm_num, n8]
    exact fieldEmbedding_rational lp _ σ
  obtain ⟨C, nC, ratY⟩ := normalize_rational_pow 3 n nn ratn8
  let Cv := (constantGenerator C).value
  have nCv : Cv ≠ 0 := constantGenerator_ne nC
  let y := n / Cv
  have ny : y ≠ 0 := div_ne_zero nn nCv
  have fixedY : y^(2^3) ∈ slashFixed (Gamma0 L) := by
    intro g hg
    rw [div_pow, map_div₀, show (2:ℕ)^3 = 8 by norm_num, n8, map_pow,
      show modularSlash g (fieldEmbedding L (fieldNorm lp (Fact.out : Nat.Prime 2) G).toMul.val) =
        fieldEmbedding L (fieldNorm lp (Fact.out : Nat.Prime 2) G).toMul.val from
        (rationalFixedEmbedding L _).property g hg, constant_mem_levelOne C g trivial]
  have hXy : X = y * Cv * Q^2 := by
    rw [hXn]
    change n * Q^2 = n / Cv * Cv * Q^2
    rw [div_mul_cancel₀ _ nCv]
  have evenY : ∀ z : ℍ, (2:ℤ) ∣ -log (towerValuation z y) := by
    intro z
    have hx : (2:ℤ) ∣ -log (towerValuation z X) := by
      rw [towerValuation_divide]
      change (2:ℤ) ∣ -log (towerValuation _ (fieldEmbedding (2*L) f.toMul.val * (etaTwistGenerator np c w).value))
      rw [map_mul, etaTwistGenerator_valuation, mul_one]
      exact inside (dividePoint two_pos z)
    have nQ : Q ≠ 0 := inv_ne_zero (mul_ne_zero nX nS)
    rw [hXy, map_mul, map_mul, map_pow, interior_valuation_constant C nC z, mul_one,
      log_mul ((map_ne_zero _).mpr ny) (pow_ne_zero _ ((map_ne_zero _).mpr nQ)), log_pow, neg_add,
      nsmul_eq_mul] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k + log (towerValuation z Q), by push_cast at hk; linarith⟩
  obtain ⟨e, we, h, ih, hy⟩ := ratEig_of_odd oddL lp y 3 ny ratY fixedY evenY
  -- Step 6 of Lemma D2 with `r = 2`
  obtain ⟨sC, hsC⟩ := exists_constant_sqrt C
  have fac : etaTwistedFunction np f c w =
      towerMultiply two_pos (etaTwistedFunction lp h e we) *
        ((constantGenerator sC).value * towerMultiply two_pos Q)^2 := by
    have ha : a = towerMultiply two_pos X := (towerMultiply_divide two_pos a).symm
    change a = _
    rw [ha, hXy, ← hy, map_mul, map_mul, map_pow, towerMultiply_constantGenerator, mul_pow,
      pow_two (constantGenerator sC).value, constantGenerator_mul, hsC]
    ring
  exact ⟨e, we, h, ih, twisted_dilation_pattern_of_square_all two_pos lp f h c e w we fac⟩

end OggCES.J0.DyadicCharacter
