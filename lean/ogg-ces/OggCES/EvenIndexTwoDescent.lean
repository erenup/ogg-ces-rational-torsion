import OggCES.EvenIndexTwoTools

/-! # Descent along `z ↦ 2z` of index two for depleted functions (paper, Lemma idx2)

Let `L = 2L'` with `L'` even, `r` an odd prime with `r² ∣ L'`, and `g` a twisted function at
level `L` whose pattern vanishes at the odd indices and is `r`-depleted. Put `X(z) = g(z/2)`,
an eigenfunction of `Γ' = Γ₀(L') ∩ Γ⁰(2)`, and `s` with `X|T = s² X` (Lemma U2).

The twist-norm `S = ∏_j s(z + 2j/r)` and `X^{(r)} = ∏_j X(z + 2j/r)` have the `r`-th powers of
the characters of `s` and `X` (twist_character_product_two). Hence `Z = X^r / X^{(r)}` and
`y_T = s^r / S` are `Γ'`-invariant, with `Z|T / Z = y_T²`. Depletion makes `X^{(r)}` a constant
times a square (Lemma opstw(b)), so `X ≡ Z` modulo squares. Normalizing `y_T` to a rational `x`
with `x · x|T = 1`, Hilbert 90 for the involution `T` gives `B` with `B|T = x B`; then
`Y = Z / B²` (suitably normalized) is rational, `Γ'`-invariant and `Y|T = ±Y`, so `Y` is a
rational eigenfunction of `Γ₀(L')`, and `X = Y · Q²`. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix UpperHalfPlane WithZero ModularGroup CongruenceFourier CongruenceSubgroup CubicCharacter
  CubicDescent DyadicCohomology IntegralFourier FourierDivisor PadicDisc ParabolicNorm
open scoped MatrixGroups

/-- Conjugation by `T` on `Γ₀(L') ∩ Γ⁰(2)`. -/
def conjT {L' : ℕ} (ev : 2 ∣ L') : descentSubgroup L' 2 →* descentSubgroup L' 2 where
  toFun g := ⟨T * g.val * T⁻¹, conj_T_mem ev g.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [mul_assoc])

theorem slashEigen_slash_T {L' : ℕ} (ev : 2 ∣ L') {x : tower} {μ : descentSubgroup L' 2 →* Mu}
    (h : SlashEigen _ x μ) : SlashEigen _ (modularSlash T x) (μ.comp (conjT ev)) := by
  intro g
  have e : T * g.val = (conjT ev g).val * T := by simp [conjT]
  rw [← modularSlash_mul, e, modularSlash_mul, h, map_mul, slash_towerMu]
  rfl

theorem slashEigen_invariant {H : Subgroup SL(2,ℤ)} {z : tower} {χ : H →* Mu}
    (h : SlashEigen H z (χ / χ)) (g : H) : modularSlash g.val z = z := by
  rw [h g, div_self', MonoidHom.one_apply, map_one, Units.val_one, one_mul]

theorem slash_T_twistProduct {r : ℕ} [NeZero r] (hr : 0 < r) (s : ℤ) (x : tower) :
    modularSlash T (twistProduct hr s x) = twistProduct hr s (modularSlash T x) := by
  unfold twistProduct
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  have := shift_slash_translation hr (s * j.val) 1 x
  simpa using this

theorem twistProduct_pow {r : ℕ} [NeZero r] (hr : 0 < r) (s : ℤ) (x : tower) (n : ℕ) :
    twistProduct hr s (x^n) = (twistProduct hr s x)^n := by
  unfold twistProduct
  simp only [map_pow, Finset.prod_pow]

theorem twistProduct_div {r : ℕ} [NeZero r] (hr : 0 < r) (s : ℤ) (x y : tower) :
    twistProduct hr s (x / y) = twistProduct hr s x / twistProduct hr s y := by
  unfold twistProduct
  simp only [map_div₀, Finset.prod_div_distrib]

theorem twistProduct_ne {r : ℕ} [NeZero r] (hr : 0 < r) (s : ℤ) {x : tower} (hx : x ≠ 0) :
    twistProduct hr s x ≠ 0 := twistProduct_ne_zero hr s hx

theorem towerDivide_constantGenerator {r : ℕ} (hr : 0 < r) (c : algebraicClosure ℚ ℂ) :
    towerDivide hr (constantGenerator c).value = (constantGenerator c).value := by
  rw [towerDivide_generator]
  apply TowerGenerator.value_eq_of_function_eq
  rfl

theorem rational_constant {a : algebraicClosure ℚ ℂ} (h : ∀ σ : ℂ ≃+* ℂ, σ a = a) :
    RationalTower (constantGenerator a).value := by
  intro σ
  rw [constantGenerator_val]
  ext e
  rw [coefficientEquiv_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact h σ
  · exact map_zero σ

/-! ### Level transport wrappers -/

theorem translation_square_at {N L' : ℕ} (np : 0 < N) (hN : N = 2 * L') (lp : 0 < L') (ev : 2 ∣ L')
    (f : Functions N) (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (oddzero : ∀ n, ¬ 2 ∣ n → (rationalFourierPattern 2 N f + twistPattern N c) n = 0) :
    ∃ y : tower, y^2 = modularSlash T (towerDivide two_pos (etaTwistedFunction np f c w)) /
      towerDivide two_pos (etaTwistedFunction np f c w) := by
  subst hN
  exact twisted_translation_square_two lp ev f inside c w oddzero

theorem depleted_square_at {N r M : ℕ} [Fact r.Prime] (odd : r ≠ 2) (np : 0 < N) (mp : 0 < M) (rM : r ∣ M)
    (hN : N = r * M) (f : Functions N) (inside : InteriorMultiple 2 f) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0)
    (dep : ∀ n > 0, patternU r (rationalFourierPattern 2 N f + twistPattern N c) n = 0) :
    ∃ (C : algebraicClosure ℚ ℂ) (y : tower), (C : ℂ) ≠ 0 ∧ RationalTower (y^2) ∧
      twistProduct (Fact.out : r.Prime).pos 1 (etaTwistedFunction np f c w) =
        (constantGenerator C).value * (towerMultiply (Fact.out : r.Prime).pos y)^2 := by
  subst hN
  have hr : r.Prime := Fact.out
  have zero : rationalFourierPattern 2 M (ParabolicNorm.fieldNorm mp hr f) + twistPattern M (rTwist r c) = 0 := by
    rw [CubicDescent.fieldNorm_pattern (r := r) mp 2 rM f, rTwist_pattern hr odd mp rM w, ← binary_patternU_add]
    funext n
    rcases n.eq_zero_or_pos with rfl | hn
    · have h0 : (rationalFourierPattern 2 (r*M) f + twistPattern (r*M) c) 0 = 0 := rfl
      simp only [patternU, Nat.zero_mul, h0, dvd_zero, if_true, mul_zero, add_zero, Pi.zero_apply]
    · exact dep n hn
  obtain ⟨y, hy⟩ := etaTwisted_square_of_zero_pattern mp _ (even_interior_fieldNorm mp rM f inside) _
    (rTwist_weight hr mp rM w) zero
  refine ⟨twistConst r (r*M) c, y, twistConstant_ne _ _, ?_, ?_⟩
  · rw [hy]; exact etaTwistedFunction_rational _ _ _ _
  · rw [twistProduct_etaTwistedFunction mp rM f c w, ← hy, map_pow]


theorem constant_slash (g : SL(2,ℤ)) (c : algebraicClosure ℚ ℂ) :
    modularSlash g (constantGenerator c).value = (constantGenerator c).value :=
  constant_mem_levelOne c g trivial

/-- Paper, Lemma idx2: descent along `z ↦ 2z` of index two for `r`-depleted twisted functions
whose pattern vanishes at the odd indices. -/
theorem dyadic_descent_index_two {L' r : ℕ} [Fact r.Prime] (odd : r ≠ 2) (lp : 0 < L')
    (ev : 2 ∣ L') (sq : r^2 ∣ L') (rat : RatEig L')
    (f : Functions (2*L')) (inside : InteriorMultiple 2 f) (c : ℕ → ℤ)
    (w : ∑ d ∈ (2*L').divisors, c d = 0)
    (support : ∀ n, ¬ 2 ∣ n → (rationalFourierPattern 2 (2*L') f + twistPattern (2*L') c) n = 0)
    (dep : ∀ n > 0, patternU r (rationalFourierPattern 2 (2*L') f + twistPattern (2*L') c) n = 0) :
    ∃ (e : ℕ → ℤ) (_ : ∑ d ∈ L'.divisors, e d = 0) (h : Functions L'), InteriorMultiple 2 h ∧
      rationalFourierPattern 2 (2*L') f + twistPattern (2*L') c =
        patternB 2 (rationalFourierPattern 2 L' h + twistPattern L' e) := by
  have hr : r.Prime := Fact.out
  have rp := hr.pos
  have np : 0 < 2*L' := by omega
  let H := descentSubgroup L' 2
  let g := etaTwistedFunction np f c w
  have ng : g ≠ 0 := etaTwistedFunction_ne_zero np f c w
  let X := towerDivide two_pos g
  have nX : X ≠ 0 := (map_ne_zero _).mpr ng
  -- (a) `X` is an eigenfunction of `Γ'`
  obtain ⟨μ, hμ⟩ : ∃ μ : H →* Mu, SlashEigen H X μ := by
    apply slashEigen_exists nX
    intro γ
    obtain ⟨G, hG, rel⟩ := (mem_descentSubgroup_iff_lift two_ne_zero γ.val).mp γ.property
    refine ⟨etaDyadicScalar c w ⟨G, hG⟩, ?_⟩
    change modularSlash γ.val (towerDivide two_pos g) = _
    rw [← divide_slash two_pos rel g]
    change towerDivide two_pos (modularSlash (⟨G, hG⟩ : Gamma0 (2*L')).val g) = _
    rw [etaTwistedFunction_slash, map_mul, towerDivide_constant]
  -- (b) the square root of `X|T / X`
  obtain ⟨s, hs⟩ := translation_square_at np rfl lp ev f inside c w support
  have nXT : modularSlash T X ≠ 0 := (map_ne_zero _).mpr nX
  have ns : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, eq_comm] at hs
    exact div_ne_zero nXT nX hs
  have hXT := slashEigen_slash_T ev hμ
  have hs2 : SlashEigen H (s^2) ((μ.comp (conjT ev)) / μ) := by
    rw [hs]; exact slashEigen_div hXT hμ
  obtain ⟨φ, hφ⟩ := slashEigen_of_sq ns hs2
  -- (c) the twist-norms
  let S := twistProduct rp 2 s
  let XR := twistProduct rp 2 X
  have hS : SlashEigen H S (φ^r) := slashEigen_twistProduct odd sq ns hφ
  have hXR : SlashEigen H XR (μ^r) := slashEigen_twistProduct odd sq nX hμ
  have nS : S ≠ 0 := twistProduct_ne rp 2 ns
  have nXR : XR ≠ 0 := twistProduct_ne rp 2 nX
  have S2 : S^2 = modularSlash T XR / XR := by
    change (twistProduct rp 2 s)^2 = modularSlash T (twistProduct rp 2 X) / twistProduct rp 2 X
    rw [← twistProduct_pow, hs, twistProduct_div, slash_T_twistProduct]
  -- (d) depletion
  obtain ⟨t, ht⟩ := sq
  have tp : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht; omega
    · exact h0
  have hM0 : 2 * L' = r * (2 * r * t) := by rw [ht]; ring
  obtain ⟨C, y, nC, ry, hdep⟩ := depleted_square_at odd np (by positivity) ⟨2*t, by ring⟩ hM0 f inside c w dep
  let W1 := towerDivide two_pos (towerMultiply rp y)
  have rW : RationalTower (W1^2) := by
    change RationalTower ((towerDivide two_pos (towerMultiply rp y))^2)
    rw [← map_pow, ← map_pow]
    exact (ry.multiply rp).divide two_pos
  have hXR' : XR = (constantGenerator C).value * W1^2 := by
    change twistProduct rp 2 (towerDivide two_pos g) = _
    have e := divide_twistProduct rp two_pos 1 g
    rw [show ((2:ℕ):ℤ) * 1 = 2 by norm_num] at e
    rw [← e, hdep, map_mul, map_pow, towerDivide_constantGenerator]
  have nCv : (constantGenerator C).value ≠ 0 := constantGenerator_ne nC
  have nW : W1 ≠ 0 := by
    intro h0
    apply nXR
    rw [hXR', h0, zero_pow two_ne_zero, mul_zero]
  -- (e) the invariant functions `Z₀ = C · Z` and `y_T`
  let Z0 := X^r / W1^2
  have nZ0 : Z0 ≠ 0 := div_ne_zero (pow_ne_zero _ nX) (pow_ne_zero _ nW)
  have hZ0 : Z0 = (constantGenerator C).value * (X^r / XR) := by
    change X^r / W1^2 = _
    rw [hXR']
    field_simp
  have invZ0 (γ : H) : modularSlash γ.val Z0 = Z0 := by
    have e := slashEigen_invariant (slashEigen_div (slashEigen_pow hμ r) hXR) γ
    rw [hZ0, map_mul, constant_slash, e]
  let yT := s^r / S
  have nyT : yT ≠ 0 := div_ne_zero (pow_ne_zero _ ns) nS
  have invy (γ : H) : modularSlash γ.val yT = yT :=
    slashEigen_invariant (slashEigen_div (slashEigen_pow hφ r) hS) γ
  have nXRT : modularSlash T XR ≠ 0 := (map_ne_zero _).mpr nXR
  have yT2 : yT^2 = modularSlash T Z0 / Z0 := by
    change (s^r / S)^2 = _
    rw [div_pow, ← pow_mul, mul_comm r 2, pow_mul, hs, S2, hZ0, map_mul, constant_slash, map_div₀, map_pow]
    field_simp
    rw [div_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero _ nX)
  -- (f) rationality
  have rX : RationalTower X := (etaTwistedFunction_rational np f c w).divide two_pos
  have rZ0 : RationalTower Z0 := (rX.pow r).div rW
  have T2 : (T^(2:ℤ) : SL(2,ℤ)) ∈ H := T_sq_mem L'
  have rZ0T : RationalTower (modularSlash T Z0) := rational_slash_T rZ0 (invZ0 ⟨_, T2⟩)
  obtain ⟨C2, nC2, ry0⟩ := normalize_rational_square yT nyT (by
    intro σ
    change coefficientEquiv σ (yT^2).val = (yT^2).val
    rw [yT2]
    exact (rZ0T.div rZ0) σ)
  let CG2 := (constantGenerator C2).value
  have nCG2 : CG2 ≠ 0 := constantGenerator_ne nC2
  let y0 := yT / CG2
  have ny0 : y0 ≠ 0 := div_ne_zero nyT nCG2
  have ry0' : RationalTower y0 := ry0
  have invy0 (γ : H) : modularSlash γ.val y0 = y0 := by
    change modularSlash γ.val (yT / CG2) = yT / CG2
    rw [map_div₀, invy, constant_slash]
  have TT (u : tower) : modularSlash T (modularSlash T u) = modularSlash (T^(2:ℤ)) u := by
    rw [← modularSlash_mul, zpow_two]
  -- `y_T · y_T|T = ±1`
  have normsq : (yT * modularSlash T yT)^2 = 1 := by
    have e1 : modularSlash T (yT^2) = modularSlash T (modularSlash T Z0) / modularSlash T Z0 := by
      rw [yT2, map_div₀]
    rw [mul_pow, ← map_pow, e1, yT2, TT, invZ0 ⟨_, T2⟩]
    have nZT : modularSlash T Z0 ≠ 0 := (map_ne_zero _).mpr nZ0
    field_simp
  have pm : yT * modularSlash T yT = 1 ∨ yT * modularSlash T yT = -1 :=
    mul_self_eq_one_iff.mp (by rw [← pow_two]; exact normsq)
  -- the constant `y₀ · y₀|T`
  obtain ⟨ε, ε2, hε⟩ : ∃ ε : ℂ, ε^2 = 1 ∧ (yT * modularSlash T yT).val = HahnSeries.C ε := by
    rcases pm with h1 | h1
    · exact ⟨1, one_pow 2, by rw [h1]; simp⟩
    · exact ⟨-1, by norm_num, by rw [h1]; simp⟩
  have hc : (y0 * modularSlash T y0).val = HahnSeries.C (ε / (C2:ℂ)^2) := by
    change ((yT / CG2) * modularSlash T (yT / CG2)).val = _
    rw [map_div₀, constant_slash, show yT / CG2 * (modularSlash T yT / CG2) = (yT * modularSlash T yT) / CG2^2 by ring]
    have cp (u : tower) (n : ℕ) : (u^n).val = u.val^n := rfl
    rw [Subfield.coe_div, hε, cp, constantGenerator_val, ← map_pow, ← map_div₀]
  obtain ⟨ca, a0, afix⟩ := norm_constant_square ry0' ny0 hc
  set a := y0.val.coeff 0 with ha
  have aalg : a ∈ algebraicClosure ℚ ℂ := by
    have e8 : ε ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.mpr
      (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [ε2]; exact isAlgebraic_one))
    have q : ε / (C2:ℂ)^2 ∈ algebraicClosure ℚ ℂ :=
      (algebraicClosure ℚ ℂ).div_mem e8 ((algebraicClosure ℚ ℂ).pow_mem C2.property 2)
    rw [ca] at q
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < 2) (mem_algebraicClosure_iff.mp q))
  have cp (u : tower) (n : ℕ) : (u^n).val = u.val^n := rfl
  let A : algebraicClosure ℚ ℂ := ⟨a, aalg⟩
  have negA : (constantGenerator (-A)).value = -(constantGenerator A).value := by
    apply Subtype.ext
    rw [Subfield.coe_neg, constantGenerator_val, constantGenerator_val]
    change HahnSeries.C (-(A:ℂ)) = -HahnSeries.C (A:ℂ)
    rw [map_neg]
  have prodA : y0 * modularSlash T y0 = ((constantGenerator A).value)^2 := by
    apply Subtype.ext
    rw [hc, cp, constantGenerator_val, ← map_pow, ca]
  -- the sign of the normalization
  have one_ne : (1 : tower) ≠ -1 := by
    intro e
    have := congrArg (fun u : tower ↦ u.val.coeff 0) e
    simp at this
    norm_num at this
  obtain ⟨A', A'fix, nA', CA2, xne⟩ : ∃ A' : algebraicClosure ℚ ℂ, (∀ σ : ℂ ≃+* ℂ, σ (A' : ℂ) = A') ∧
      (A' : ℂ) ≠ 0 ∧ ((constantGenerator A').value)^2 = ((constantGenerator A).value)^2 ∧
      y0 / (constantGenerator A').value ≠ -1 := by
    by_cases h : y0 / (constantGenerator A).value = -1
    · refine ⟨-A, fun σ ↦ ?_, ?_, by rw [negA, neg_sq], ?_⟩
      · change σ (-(a:ℂ)) = -(a:ℂ)
        rw [map_neg, afix]
      · change -(a:ℂ) ≠ 0
        exact neg_ne_zero.mpr a0
      · rw [negA, div_neg, h, neg_neg]
        exact one_ne
    · exact ⟨A, afix, a0, rfl, h⟩
  let CA := (constantGenerator A').value
  have nCA : CA ≠ 0 := constantGenerator_ne nA'
  let x := y0 / CA
  have rx : RationalTower x := ry0'.div (rational_constant A'fix)
  have invx (γ : H) : modularSlash γ.val x = x := by
    change modularSlash γ.val (y0 / CA) = y0 / CA
    rw [map_div₀, invy0, constant_slash]
  have xx : x * modularSlash T x = 1 := by
    change y0 / CA * modularSlash T (y0 / CA) = 1
    rw [map_div₀, constant_slash, show y0 / CA * (modularSlash T y0 / CA) = (y0 * modularSlash T y0) / CA^2 by ring,
      prodA, CA2, div_self (pow_ne_zero _ (constantGenerator_ne a0))]
  have xTT : modularSlash T (modularSlash T x) = x := by rw [TT, invx ⟨_, T2⟩]
  -- Hilbert 90 for the involution `T`
  let B := 1 + modularSlash T x
  have nB : B ≠ 0 := by
    intro h0
    have m1 : modularSlash T x = -1 := by linear_combination h0
    apply xne
    have := xx
    rw [m1] at this
    linear_combination -this
  have BT : modularSlash T B = x * B := by
    change modularSlash T (1 + modularSlash T x) = x * (1 + modularSlash T x)
    rw [map_add, map_one, xTT]
    linear_combination -xx
  have rB : RationalTower B := RationalTower.one.add (rational_slash_T rx (invx ⟨_, T2⟩))
  have invB (γ : H) : modularSlash γ.val B = B := by
    change modularSlash γ.val (1 + modularSlash T x) = 1 + modularSlash T x
    rw [map_add, map_one, ← modularSlash_mul]
    have e : T * γ.val = (conjT ev γ).val * T := by simp [conjT]
    rw [e, modularSlash_mul, invx]
  -- the descended function
  let Y0 := Z0 / B^2
  have nY0 : Y0 ≠ 0 := div_ne_zero nZ0 (pow_ne_zero _ nB)
  have rY : RationalTower Y0 := rZ0.div (rB.pow 2)
  have invY (γ : H) : modularSlash γ.val Y0 = Y0 := by
    change modularSlash γ.val (Z0 / B^2) = Z0 / B^2
    rw [map_div₀, map_pow, invZ0, invB]
  let ρ := (CG2 * CA)^2
  have Z0T : modularSlash T Z0 = yT^2 * Z0 := by rw [yT2, div_mul_cancel₀ _ nZ0]
  have yTx : yT = CG2 * CA * x := by
    change yT = CG2 * CA * (yT / CG2 / CA)
    field_simp
  have YT : modularSlash T Y0 = ρ * Y0 := by
    change modularSlash T (Z0 / B^2) = (CG2 * CA)^2 * (Z0 / B^2)
    rw [map_div₀, map_pow, Z0T, BT, yTx]
    have nx : x ≠ 0 := div_ne_zero ny0 nCA
    field_simp
  have ρT : modularSlash T ρ = ρ := by
    change modularSlash T ((CG2 * CA)^2) = _
    rw [map_pow, map_mul, constant_slash, constant_slash]
  have ρ2 : ρ^2 = 1 := by
    have e := invY ⟨_, T2⟩
    change modularSlash (T^(2:ℤ)) Y0 = Y0 at e
    rw [← TT, YT, map_mul, ρT, YT] at e
    have : (ρ^2 - 1) * Y0 = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h nY0
  have fixedY : Y0^(2^1) ∈ slashFixed (Gamma0 L') := by
    have Tsq : modularSlash T (Y0^2) = Y0^2 := by
      rw [map_pow, YT, mul_pow, ρ2, one_mul]
    intro γ hγ
    rw [pow_one]
    rcases gammaZero_split ev hγ with h | h
    · rw [map_pow, invY ⟨γ, h⟩]
    · have e : γ = (γ * T⁻¹) * T := by group
      rw [e, modularSlash_mul, map_pow, invY ⟨_, h⟩]
      exact Tsq
  -- `X^r = Y₀ (B W₁)²`
  have XrY : X^r = Y0 * (B * W1)^2 := by
    change X^r = Z0 / B^2 * (B * W1)^2
    change X^r = X^r / W1^2 / B^2 * (B * W1)^2
    field_simp
  have evenX (z : ℍ) : (2:ℤ) ∣ -log (towerValuation z X) := by
    rw [towerValuation_divide]
    change (2:ℤ) ∣ -log (towerValuation _ (fieldEmbedding (2*L') f.toMul.val * (etaTwistGenerator np c w).value))
    rw [map_mul, etaTwistGenerator_valuation, mul_one]
    exact inside (dividePoint two_pos z)
  have evenY (z : ℍ) : (2:ℤ) ∣ -log (towerValuation z Y0) := by
    have nBW : B * W1 ≠ 0 := mul_ne_zero nB nW
    have e := congrArg (fun u ↦ -log (towerValuation z u)) XrY
    rw [map_pow, map_mul, map_pow, log_pow, log_mul ((map_ne_zero _).mpr nY0)
      (pow_ne_zero _ ((map_ne_zero _).mpr nBW)), log_pow, nsmul_eq_mul, nsmul_eq_mul] at e
    obtain ⟨m, hm⟩ := evenX z
    refine ⟨(r:ℤ) * m + log (towerValuation z (B * W1)), ?_⟩
    push_cast at e
    linear_combination -e + (r:ℤ) * hm
  obtain ⟨e', we', h, ih, hY⟩ := rat lp Y0 1 nY0 rY fixedY evenY
  -- the final factorization
  obtain ⟨k, hk⟩ := hr.odd_of_ne_two odd
  let Q := B * W1 / X^k
  have XQ : X = Y0 * Q^2 := by
    have nXk : X^k ≠ 0 := pow_ne_zero _ nX
    change X = Y0 * (B * W1 / X^k)^2
    rw [div_pow, ← pow_mul, ← mul_div_assoc, ← XrY, hk, eq_div_iff (pow_ne_zero _ nX)]
    ring
  have fac : etaTwistedFunction np f c w =
      towerMultiply two_pos (etaTwistedFunction lp h e' we') * (towerMultiply two_pos Q)^2 := by
    have hg : g = towerMultiply two_pos X := (towerMultiply_divide two_pos g).symm
    change g = _
    rw [hg, XQ, map_mul, map_pow, hY]
  exact ⟨e', we', h, ih, twisted_dilation_pattern_of_square_all two_pos lp f h c e' w we' fac⟩

end OggCES.J0.DyadicCharacter
