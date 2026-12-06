import OggCES.EvenAllLevelFactorization

/-! # No constant patterns at the levels `2^j` (paper, Lemma noconst)

A twisted function `g` at level `N = 2^j` cannot have the constant pattern `1`. Otherwise
`g / ε₃`, `ε₃ = (η(z)/η(3z))³`, has its pattern supported on the multiples of `3` at level
`3N`, so Lemma D2 gives `g / ε₃ = G(3z) · k²` with `G` twisted at level `N`. The multipliers
of `g` and of `G(3z)` are trivial at an element `D ∈ Γ₀(3N)` that is the identity modulo a
large multiple of `16N` and `diag(2,2)` modulo `3`, while that of `ε₃` is the Legendre symbol
`(2/3) = -1`. Hence `k|D = ±i k` and `k|D² = -k`; but `D²` is upper unipotent modulo `3`, so a
power `(D²)^{3^v}` with odd exponent fixes `k`, a contradiction. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open UpperHalfPlane WithZero Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier
  TernaryUnits DyadicCohomology IntegralFourier FourierDivisor CubicDescent LargePrime PadicDisc
open scoped MatrixGroups

/-- Lemma D2 with its factorization in the tower. -/
theorem dyadic_twisted_descent_fac {r M : ℕ} [hp : Fact r.Prime] (orr : Odd r)
    (mp : 0 < M) (cop : r.Coprime M) (rat : RatEig M) (f : Functions (r*M))
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ (r*M).divisors, c d = 0)
    (support : ∀ n > 0, ¬ r ∣ n → rationalFourierPattern 2 (r*M) f n + twistPattern (r*M) c n = 0) :
    ∃ (e : ℕ → ℤ) (we : ∑ d ∈ M.divisors, e d = 0) (h : Functions M) (k : tower), k ≠ 0 ∧
      etaTwistedFunction (Nat.mul_pos hp.out.pos mp) f c w =
        towerMultiply hp.out.pos (etaTwistedFunction mp h e we) * k^2 := by
  have rp := hp.out.pos
  let np := Nat.mul_pos rp mp
  let a := etaTwistedFunction np f c w
  have root := supported_twist_translation_square_all rp orr np f inside c w support
  have upper : ∀ g ∈ Gamma0 (r*M), ∃ c' : Mu, modularSlash g a = (towerMu c').val * a :=
    fun g hg ↦ ⟨_, etaTwistedFunction_slash np f c w ⟨g, hg⟩⟩
  obtain ⟨v, k, θ, nv, nk, fac, law, ratv, _⟩ :=
    rational_dilation_of_translation_square orr mp cop a (etaTwistedFunction_ne_zero np f c w)
      (etaTwistedFunction_galois np f c w) upper root
  obtain ⟨j, fixed⟩ := dyadic_eigen_power_fixed nv θ law
  have even := lower_eigen_even_orders_all rp np f inside c w nv nk fac
  obtain ⟨e, we, h, _, shape⟩ := rat mp v j nv ratv fixed even
  rw [shape] at fac
  exact ⟨e, we, h, k, nk, fac⟩

/-! ### Integer multiples and divisor values -/

theorem etaChar_zsmul {N : ℕ} {a : ℕ → ℤ} (ha : ∑ d ∈ N.divisors, a d = 0) (n : ℤ)
    (hn : ∑ d ∈ N.divisors, (n • a) d = 0) (g : Gamma0 N) :
    etaChar (n • a) hn g = (etaChar a ha g)^n := by
  rw [etaChar_apply, etaChar_apply]
  apply etaTwistMultiplier_eq_of_transform _ _ g _ ⟨Complex.I, by simp⟩
  have pw (z : ℍ) : etaTwist N (n • a) z = (etaTwist N a z)^n := by
    change ∏ d ∈ N.divisors, ModularForm.eta ((d:ℂ)*(z:ℂ))^(3*(n • a) d) =
      (∏ d ∈ N.divisors, ModularForm.eta ((d:ℂ)*(z:ℂ))^(3*a d))^n
    rw [← Finset.prod_zpow]
    apply Finset.prod_congr rfl
    intro d _
    rw [← _root_.zpow_mul, Pi.smul_apply, smul_eq_mul]
    ring_nf
  rw [pw, pw, etaTwist_transform_all a ha g, mul_zpow, Units.val_zpow_eq_zpow_val]

theorem etaChar_congr_divisors {N : ℕ} {a b : ℕ → ℤ} (h : ∀ d ∈ N.divisors, a d = b d)
    (ha : ∑ d ∈ N.divisors, a d = 0) (hb : ∑ d ∈ N.divisors, b d = 0) (g : Gamma0 N) :
    etaChar a ha g = etaChar b hb g := by
  rw [etaChar_apply, etaChar_apply]
  apply etaTwistMultiplier_eq_of_transform _ _ g _ ⟨Complex.I, by simp⟩
  have same (z : ℍ) : etaTwist N a z = etaTwist N b z := by
    change ∏ d ∈ N.divisors, ModularForm.eta ((d:ℂ)*(z:ℂ))^(3*a d) =
      ∏ d ∈ N.divisors, ModularForm.eta ((d:ℂ)*(z:ℂ))^(3*b d)
    exact Finset.prod_congr rfl (fun d hd ↦ by rw [h d hd])
  rw [same, same]
  exact etaTwist_transform_all b hb g _

/-! ### Eta multipliers at two-power levels are congruence characters modulo `16 N` -/

theorem gamma_entries {n : ℕ} {g : SL(2,ℤ)} (h : g ∈ Gamma n) :
    (n:ℤ) ∣ g 0 0 - 1 ∧ (n:ℤ) ∣ g 0 1 ∧ (n:ℤ) ∣ g 1 0 ∧ (n:ℤ) ∣ g 1 1 - 1 := by
  obtain ⟨a, b, c, d⟩ := Gamma_mem.mp h
  refine ⟨?_, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp b, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp c, ?_⟩
  · have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (g 0 0) n).mp (by rw [a]; simp)
    exact this
  · have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (g 1 1) n).mp (by rw [d]; simp)
    exact this

theorem gamma_of_entries {n : ℕ} {g : SL(2,ℤ)} (a : (n:ℤ) ∣ g 0 0 - 1) (b : (n:ℤ) ∣ g 0 1)
    (c : (n:ℤ) ∣ g 1 0) (d : (n:ℤ) ∣ g 1 1 - 1) : g ∈ Gamma n := by
  apply Gamma_mem.mpr
  refine ⟨?_, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr b, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr c, ?_⟩
  · have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (g 0 0) n).mpr a
    simpa using this.symm
  · have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (g 1 1) n).mpr d
    simpa using this.symm

theorem etaChar_two_power (j : ℕ) : ∀ (c : ℕ → ℤ) (w : ∑ d ∈ (2^j).divisors, c d = 0)
    (γ : Gamma0 (2^j)), γ.val ∈ Gamma (16 * 2^j) → etaChar c w γ = 1 := by
  induction j with
  | zero =>
    intro c w γ _
    rw [etaChar_apply]
    apply etaTwistMultiplier_eq_of_transform _ _ γ 1 ⟨Complex.I, by simp⟩
    have c1 : c 1 = 0 := by simpa using w
    simp [etaTwist, etaProduct, c1]
  | succ j ih =>
    intro c w γ hγ
    have np : 0 < 2^(j+1) := by positivity
    have δp : 0 < 2^j := by positivity
    have dj : 2 * 2^j ∣ 2^(j+1) := ⟨1, by ring⟩
    have dj' : 2^j ∣ 2^(j+1) := ⟨2, by ring⟩
    let P := pair (2^j) (2 * 2^j)
    have wP : ∑ d ∈ (2^(j+1)).divisors, P d = 0 := pair_dilated_weight np δp dj
    let n := c (2 * 2^j)
    let c' := c + n • P
    have wn : ∑ d ∈ (2^(j+1)).divisors, (n • P) d = 0 := by
      simp only [Pi.smul_apply]; rw [← Finset.smul_sum, wP, smul_zero]
    have wc' : ∑ d ∈ (2^(j+1)).divisors, c' d = 0 := weight_add w wn
    have ne : (2 * 2^j : ℕ) ≠ 2^j := by omega
    have top : c' (2 * 2^j) = 0 := by
      simp [c', n, P, pair, ne]
    let c'' := extendExponent (2^j) c'
    have agree : ∀ d ∈ (2^(j+1)).divisors, c' d = c'' d := by
      intro d hd
      simp only [c'', extendExponent]
      split_ifs with h
      · rfl
      · obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.dvd_of_mem_divisors hd)
        have ij : i = j + 1 := by
          by_contra hne
          exact h (pow_dvd_pow 2 (by omega))
        subst ij
        rw [show 2^(j+1) = 2 * 2^j by ring, top]
    have supp : ∀ δ, c'' δ ≠ 0 → δ ∣ 2^j := by
      intro δ hδ
      simp only [c'', extendExponent] at hδ
      split_ifs at hδ with h
      · exact h
      · exact absurd rfl hδ
    have w'' : ∑ d ∈ (2^(j+1)).divisors, c'' d = 0 := by
      rw [← Finset.sum_congr rfl agree]; exact wc'
    have wj : ∑ d ∈ (2^j).divisors, c'' d = 0 := by
      rw [← w'']
      apply Finset.sum_subset (Nat.divisors_subset_of_dvd np.ne' dj')
      intro δ _ hδ
      by_contra h
      exact hδ (Nat.mem_divisors.mpr ⟨supp δ h, δp.ne'⟩)
    have e1 : etaChar c' wc' γ = 1 := by
      rw [etaChar_congr_divisors agree wc' w'' γ, etaChar_restrict np dj' c'' supp wj w'' γ]
      exact ih c'' wj _ (TraceCongruence.gamma_anti ⟨2, by ring⟩ hγ)
    -- the factor `(η(2ʲz)/η(2ʲ⁺¹z))³`
    have e2 : etaChar P wP γ = 1 := by
      obtain ⟨a1, b1, c1, d1⟩ := gamma_entries hγ
      have c0 : ((2^(j+1) : ℕ) : ℤ) ∣ γ.val 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp γ.property)
      obtain ⟨t, ht⟩ := c0
      have det := (det_fin_two γ.val.val).symm.trans γ.val.property
      let h : SL(2,ℤ) := ⟨!![γ.val 0 0, ((2^j : ℕ) : ℤ) * γ.val 0 1; 2 * t, γ.val 1 1], by
        rw [det_fin_two_of]
        have e : γ.val 1 0 = ((2^j : ℕ) : ℤ) * (2 * t) := by rw [ht]; push_cast; ring
        change γ.val 0 0 * γ.val 1 1 - γ.val 0 1 * γ.val 1 0 = 1 at det
        rw [e] at det
        linear_combination det⟩
      have hmem : h ∈ Gamma0 2 := by
        apply Gamma0_mem.mpr
        change (((2 * t : ℤ)) : ZMod 2) = 0
        push_cast
        rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
      have rel : DilationRel (2^j) γ.val h := by
        refine ⟨rfl, rfl, ?_, rfl⟩
        change γ.val 1 0 = ((2^j : ℕ) : ℤ) * (2 * t)
        rw [ht]; push_cast; ring
      have h16 : h ∈ Gamma 16 := by
        have d16 : ((16 : ℕ) : ℤ) ∣ ((16 * 2^(j+1) : ℕ) : ℤ) := by exact_mod_cast dvd_mul_right 16 _
        refine gamma_of_entries (d16.trans a1) ?_ ?_ (d16.trans d1)
        · change ((16:ℕ):ℤ) ∣ ((2^j : ℕ) : ℤ) * γ.val 0 1
          exact dvd_mul_of_dvd_right (d16.trans b1) _
        · change ((16:ℕ):ℤ) ∣ 2 * t
          rw [ht] at c1
          have : ((16 * 2^(j+1) : ℕ) : ℤ) ∣ ((2^(j+1) : ℕ) : ℤ) * (16 * t) := by
            rw [show ((2^(j+1) : ℕ) : ℤ) * (16 * t) = (16 * 2^(j+1) : ℕ) * t by push_cast; ring]
            exact dvd_mul_right _ _
          obtain ⟨s, hs⟩ := c1
          have tp : (2:ℤ)^(j+1) ≠ 0 := by positivity
          have : t = 16 * s := by
            push_cast at hs
            have := mul_left_cancel₀ tp (show (2:ℤ)^(j+1) * t = (2:ℤ)^(j+1) * (16 * s) by rw [hs]; ring)
            exact this
          rw [this]
          exact ⟨2 * s, by push_cast; ring⟩
      rw [etaChar_apply, etaTwistMultiplier_pair_dilated np δp dj wP γ ⟨h, hmem⟩ rel]
      exact congrArg Units.val (levelTwo_eta_level16 ⟨h, hmem⟩ h16) |>.trans rfl |> fun e ↦ by
        exact Units.ext (by simpa using e)
    -- combine
    have hc : c = c' + (-n) • P := by
      funext d
      simp only [c', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have wm : ∑ d ∈ (2^(j+1)).divisors, ((-n) • P) d = 0 := by
      simp only [Pi.smul_apply]; rw [← Finset.smul_sum, wP, smul_zero]
    rw [etaChar_congr hc w (weight_add wc' wm), etaChar_add wc' wm, etaChar_zsmul wP (-n) wm, e1, e2,
      _root_.one_zpow, one_mul]


/-! ### The contradiction -/

/-- The fourth root of unity `i` as a two-power root of unity. -/
def iMu : Mu := ⟨Units.mk0 Complex.I Complex.I_ne_zero, 2, by
  apply Units.ext
  simp [pow_succ, Complex.I_mul_I]⟩

theorem iMu_sq : iMu^2 = muSign := by
  apply Subtype.ext
  apply Units.ext
  change Complex.I^2 = -1
  rw [Complex.I_sq]

theorem towerMu_iMu_sq : ((towerMu iMu).val)^2 = -1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow, iMu_sq, towerMu_sign]

theorem slash_pow (g : SL(2,ℤ)) (k : tower) (n : ℕ) :
    modularSlash (g^(n+1)) k = modularSlash g (modularSlash (g^n) k) := by
  rw [pow_succ, modularSlash_mul]

theorem three_not_dvd_two_pow (j : ℕ) : ¬ 3 ∣ 2^j := by
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  omega

theorem pair_one_three_pattern {L : ℕ} (lp : 0 < L) (w : ∑ d ∈ L.divisors, pair 1 3 d = 0) {n : ℕ}
    (hn : 0 < n) (n3 : ¬ 3 ∣ n) : twistPattern L (pair 1 3) n = 1 := by
  rw [twistPattern_gcd lp _ w]
  have gp : 0 < n.gcd L := Nat.gcd_pos_of_pos_left _ hn
  have g3 : (3 : ℕ) ∉ (n.gcd L).divisors := fun h ↦ n3 ((Nat.dvd_of_mem_divisors h).trans (Nat.gcd_dvd_left _ _))
  have g1 : (1 : ℕ) ∈ (n.gcd L).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, gp.ne'⟩
  unfold pair
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos g1, if_neg g3]
  simp

set_option maxHeartbeats 1800000 in
/-- Paper, Lemma noconst, at the levels `2^j`, `j ≥ 2`. -/
theorem no_constant : NoConstant := by
  rintro L ⟨j, _, rfl⟩ e he const
  set N := 2^j with hN
  have np : 0 < N := by positivity
  have three : ¬ 3 ∣ N := three_not_dvd_two_pow j
  have cop : Nat.Coprime 3 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr three
  obtain ⟨f, c, inside, w, rfl⟩ := he
  have n3 : 0 < 3 * N := by positivity
  obtain ⟨insideR, _, patR⟩ := twisted_raise np n3 (dvd_mul_left N 3) f inside c w
  have w3 := extendExponent_weight n3 (dvd_mul_left N 3) w
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have w13 : ∑ d ∈ (3*N).divisors, pair 1 3 d = 0 := pair_weight n3 (dvd_mul_right 3 N)
  let c3 := extendExponent N c
  let c4 := c3 - pair 1 3
  have w4 : ∑ d ∈ (3*N).divisors, c4 d = 0 := by
    change ∑ d ∈ (3*N).divisors, (extendExponent N c d - pair 1 3 d) = 0
    rw [Finset.sum_sub_distrib, w3, w13, sub_zero]
  have support : ∀ n > 0, ¬ 3 ∣ n →
      rationalFourierPattern 2 (3*N) (Forgetful.pullFunctions (dvd_mul_left N 3) f) n +
        twistPattern (3*N) c4 n = 0 := by
    intro n hn hn3
    have pr := congrFun patR n
    simp only [Pi.add_apply] at pr
    rw [show c4 = c3 - pair 1 3 from rfl, twistPattern_sub, Pi.sub_apply, ← add_sub_assoc, pr,
      pair_one_three_pattern n3 w13 hn hn3]
    have := const n hn
    simp only [Pi.add_apply] at this
    rw [this, sub_self]
  obtain ⟨e1, we1, h1, k, nk, fac⟩ := dyadic_twisted_descent_fac (r := 3) (by decide) np cop
    (ratEig_all np) _ insideR c4 w4 support
  -- the period of `k` and the matrix `D`
  obtain ⟨m, hm⟩ := exists_principal_fixed k
  set v := (m : ℕ).factorization 3
  set M0 := 16 * N * ordCompl[3] (m : ℕ)
  have oc3 : ¬ 3 ∣ ordCompl[3] (m : ℕ) := Nat.not_dvd_ordCompl Nat.prime_three m.property.ne'
  have M03 : ¬ 3 ∣ M0 := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h1 | h1
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h1 with h2 | h2
      · omega
      · exact three h2
    · exact oc3 h1
  have ocp : 0 < ordCompl[3] (m : ℕ) := Nat.ordCompl_pos 3 m.property.ne'
  have M0p : 0 < M0 := by positivity
  obtain ⟨q, hq⟩ : (3:ℤ) ∣ (M0:ℤ)^2 + 2 := by
    have hz : ((M0 : ℕ) : ZMod 3) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact M03
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x^2 + 2 = 0) _ hz
  let D : SL(2,ℤ) := ⟨!![1 + (M0:ℤ)^2, (M0:ℤ) * q; 3 * (M0:ℤ), 1 + (M0:ℤ)^2], by
    rw [det_fin_two_of]; linear_combination (M0:ℤ)^2 * hq⟩
  have M16 : 16 * N ∣ M0 := ⟨ordCompl[3] (m : ℕ), rfl⟩
  have DΓ : D ∈ Gamma0 (3*N) := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    change ((3*N : ℕ) : ℤ) ∣ 3 * (M0:ℤ)
    obtain ⟨t, ht⟩ := M16
    exact ⟨16 * t, by rw [ht]; push_cast; ring⟩
  have DM : D ∈ Gamma M0 := gamma_of_entries
    (by change (M0:ℤ) ∣ 1 + (M0:ℤ)^2 - 1; exact ⟨M0, by ring⟩)
    (by change (M0:ℤ) ∣ (M0:ℤ) * q; exact dvd_mul_right _ _)
    (by change (M0:ℤ) ∣ 3 * (M0:ℤ); exact dvd_mul_left _ _)
    (by change (M0:ℤ) ∣ 1 + (M0:ℤ)^2 - 1; exact ⟨M0, by ring⟩)
  let gD : Gamma0 (3*N) := ⟨D, DΓ⟩
  -- the multiplier of `g / ε₃` at `D`
  have supp3 : ∀ δ, extendExponent N c δ ≠ 0 → δ ∣ N := by
    intro δ hδ
    unfold extendExponent at hδ
    split_ifs at hδ with h
    · exact h
    · exact absurd rfl hδ
  have val3 : etaChar (extendExponent N c) w3 gD = 1 := by
    rw [etaChar_restrict n3 (dvd_mul_left N 3) _ supp3 (by
      have : ∑ d ∈ N.divisors, extendExponent N c d = ∑ d ∈ N.divisors, c d :=
        Finset.sum_congr rfl (fun d hd ↦ by simp [extendExponent, Nat.dvd_of_mem_divisors hd])
      rw [this]; exact w) w3 gD]
    have := etaChar_two_power j (extendExponent N c) (by
      have : ∑ d ∈ (2^j).divisors, extendExponent N c d = ∑ d ∈ (2^j).divisors, c d :=
        Finset.sum_congr rfl (fun d hd ↦ by simp [extendExponent, hN, Nat.dvd_of_mem_divisors hd])
      rw [this]; exact w) (gammaAtDivisor (dvd_mul_left N 3) gD)
      (TraceCongruence.gamma_anti M16 DM)
    exact this
  have valP : etaChar (pair 1 3) w13 gD = -1 := by
    rw [etaChar_apply, etaTwistMultiplier_pair_odd n3 (dvd_mul_right 3 N) (by decide) (by decide) w13 gD]
    apply Units.ext
    rw [etaCubeJacobiCharacter_value]
    have q0 : quarticExponent (gammaAtDivisor (dvd_mul_right 3 N) gD).val = 0 :=
      quartic_principal (TraceCongruence.gamma_anti ((show 4 ∣ 16 * N from ⟨4 * N, by ring⟩).trans M16) DM)
    rw [q0]
    change (Complex.I ^ 0) ^ ((1 - (3:ℤ)) / 2) * (jacobiSym (1 + (M0:ℤ)^2) 3 : ℂ) = -1
    have mod3 : (1 + (M0:ℤ)^2) % ((3:ℕ):ℤ) = 2 := by push_cast; omega
    rw [jacobiSym.mod_left, mod3]
    norm_num
  have val4 : etaChar c4 w4 gD = -1 := by
    have split : etaChar (extendExponent N c) w3 gD = etaChar c4 w4 gD * etaChar (pair 1 3) w13 gD := by
      rw [← etaChar_add w4 w13 (weight_add w4 w13)]
      exact etaChar_congr (by funext d; simp [c4, c3]) _ _ _
    rw [val3, valP] at split
    apply Units.ext
    have h := congrArg Units.val split
    simp only [Units.val_mul, Units.val_one, Units.val_neg] at h ⊢
    linear_combination h
  -- slashes at `D`
  let g4 := etaTwistedFunction n3 (Forgetful.pullFunctions (dvd_mul_left N 3) f) c4 w4
  have slash4 : modularSlash D g4 = -g4 := by
    have e := etaTwistedFunction_slash n3 (Forgetful.pullFunctions (dvd_mul_left N 3) f) c4 w4 gD
    have sc : etaDyadicScalar c4 w4 gD = muSign := by
      apply Subtype.ext
      exact val4
    change modularSlash gD.val g4 = _
    rw [e, sc, towerMu_sign, neg_one_mul]
  let G := etaTwistedFunction np h1 e1 we1
  let D' : SL(2,ℤ) := ⟨!![1 + (M0:ℤ)^2, 3 * ((M0:ℤ) * q); (M0:ℤ), 1 + (M0:ℤ)^2], by
    rw [det_fin_two_of]; linear_combination (M0:ℤ)^2 * hq⟩
  have D'Γ : D' ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    change (N : ℤ) ∣ (M0:ℤ)
    obtain ⟨t, ht⟩ := M16
    exact ⟨16 * t, by rw [ht]; push_cast; ring⟩
  have rel : DilationRel 3 D D' := by
    refine ⟨rfl, ?_, ?_, rfl⟩
    · change 3 * ((M0:ℤ) * q) = ((3:ℕ):ℤ) * ((M0:ℤ) * q); push_cast; ring
    · change 3 * (M0:ℤ) = ((3:ℕ):ℤ) * (M0:ℤ); push_cast; ring
  have D'16 : D' ∈ Gamma (16 * N) := by
    obtain ⟨t, ht⟩ := M16
    have dM : ((16 * N : ℕ) : ℤ) ∣ (M0:ℤ) := ⟨t, by rw [ht]; push_cast; ring⟩
    exact gamma_of_entries
      (by change ((16*N:ℕ):ℤ) ∣ 1 + (M0:ℤ)^2 - 1; rw [show 1 + (M0:ℤ)^2 - 1 = (M0:ℤ) * M0 by ring]
          exact dvd_mul_of_dvd_left dM _)
      (by change ((16*N:ℕ):ℤ) ∣ 3 * ((M0:ℤ) * q); exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dM _) _)
      (by change ((16*N:ℕ):ℤ) ∣ (M0:ℤ); exact dM)
      (by change ((16*N:ℕ):ℤ) ∣ 1 + (M0:ℤ)^2 - 1; rw [show 1 + (M0:ℤ)^2 - 1 = (M0:ℤ) * M0 by ring]
          exact dvd_mul_of_dvd_left dM _)
  have slashG : modularSlash D (towerMultiply three_pos G) = towerMultiply three_pos G := by
    apply (towerDivide three_pos).injective
    rw [divide_slash three_pos rel, towerDivide_multiply]
    have e := etaTwistedFunction_slash np h1 e1 we1 ⟨D', D'Γ⟩
    have sc : etaDyadicScalar e1 we1 ⟨D', D'Γ⟩ = 1 := by
      apply Subtype.ext
      exact etaChar_two_power j e1 (by rw [← hN]; exact we1) ⟨D', D'Γ⟩ D'16
    change modularSlash (⟨D', D'Γ⟩ : Gamma0 N).val G = G
    rw [e, sc, map_one, Units.val_one, one_mul]
  have nG : towerMultiply three_pos G ≠ 0 := (map_ne_zero _).mpr (etaTwistedFunction_ne_zero np h1 e1 we1)
  have kD2 : (modularSlash D k)^2 = -(k^2) := by
    have e := congrArg (modularSlash D) fac
    change modularSlash D g4 = modularSlash D (towerMultiply three_pos G * k^2) at e
    rw [slash4, map_mul, slashG, map_pow, show g4 = towerMultiply three_pos G * k^2 from fac] at e
    have := mul_left_cancel₀ nG (show towerMultiply three_pos G * (modularSlash D k)^2 =
      towerMultiply three_pos G * (-(k^2)) by rw [← e]; ring)
    exact this
  let ι := modularSlash D k / k
  have ι2 : ι^2 = ((towerMu iMu).val)^2 := by
    change (modularSlash D k / k)^2 = _
    rw [div_pow, kD2, towerMu_iMu_sq, neg_div, div_self (pow_ne_zero _ nk)]
  have ιconst : modularSlash D ι = ι := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ι2 with h | h <;> rw [h]
    · exact slash_towerMu D iMu
    · rw [map_neg, slash_towerMu]
  have kD : modularSlash D k = ι * k := by
    change modularSlash D k = modularSlash D k / k * k
    rw [div_mul_cancel₀ _ nk]
  have kDD : modularSlash (D^2) k = -k := by
    rw [pow_two, modularSlash_mul, kD, map_mul, ιconst, kD, ← mul_assoc, ← pow_two, ι2, towerMu_iMu_sq]
    ring
  have kpow : ∀ n : ℕ, modularSlash ((D^2)^n) k = (-1)^n * k := by
    intro n
    induction n with
    | zero => rw [pow_zero, modularSlash_one, pow_zero, one_mul]
    | succ n ihn =>
      rw [pow_succ, modularSlash_mul, ihn, map_mul, map_pow, map_neg, map_one, kDD]
      ring
  -- an odd power of `D²` lies in `Γ(m)`
  have hz : ((M0 : ℕ) : ZMod 3)^2 = 1 := by
    have hz0 : ((M0 : ℕ) : ZMod 3) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact M03
    exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x^2 = 1) _ hz0
  have D2three : (D^2)^3 ∈ Gamma 3 := by
    have mat : (D^2 : SL(2,ℤ)).val = !![1 + (M0:ℤ)^2, (M0:ℤ) * q; 3 * (M0:ℤ), 1 + (M0:ℤ)^2] *
        !![1 + (M0:ℤ)^2, (M0:ℤ) * q; 3 * (M0:ℤ), 1 + (M0:ℤ)^2] := by
      rw [pow_two]; rfl
    have three0 : (3 : ZMod 3) = 0 := by decide
    have hz' : ((M0:ℤ) : ZMod 3)^2 = 1 := by exact_mod_cast hz
    apply unipotent_pow_mem
    · change (((D^2 : SL(2,ℤ)).val 0 0 : ℤ) : ZMod 3) = 1
      rw [mat]
      simp only [Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination (((M0:ℕ):ZMod 3)^2 + 3) * hz + (1 + ((M0:ℕ):ZMod 3)^2 * (q : ZMod 3)) * three0
    · change (((D^2 : SL(2,ℤ)).val 1 0 : ℤ) : ZMod 3) = 0
      rw [mat]
      simp only [Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
      push_cast
      rw [three0]
      ring
    · change (((D^2 : SL(2,ℤ)).val 1 1 : ℤ) : ZMod 3) = 1
      rw [mat]
      simp only [Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
      push_cast
      linear_combination (((M0:ℕ):ZMod 3)^2 + 3) * hz + (1 + ((M0:ℕ):ZMod 3)^2 * (q : ZMod 3)) * three0
  have p3 : (D^2)^(3^v) ∈ Gamma (3^v) := pow_mem_principal_pow D2three v
  have pM : (D^2)^(3^v) ∈ Gamma M0 := (Gamma M0).pow_mem ((Gamma M0).pow_mem DM 2) _
  have cop' : Nat.Coprime (3^v) M0 :=
    Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr M03)
  have both := mem_principal_mul cop' p3 pM
  have dvd : (m : ℕ) ∣ 3^v * M0 := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self (m : ℕ) 3]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  have fix := hm _ (TraceCongruence.gamma_anti dvd both)
  rw [kpow, (Odd.pow (by decide : Odd 3)).neg_one_pow, neg_one_mul] at fix
  have two : (2 : tower) * k = 0 := by linear_combination -fix
  have two0 : (2 : tower) ≠ 0 := by
    intro h2
    have h3 : (HahnSeries.C (2:ℂ) : PuiseuxAmbient) = HahnSeries.C 0 := by
      rw [map_ofNat, map_zero]
      exact congrArg Subtype.val h2
    have := HahnSeries.C_injective h3
    norm_num at this
  rcases mul_eq_zero.mp two with h | h
  · exact two0 h
  · exact nk h

end OggCES.J0.DyadicCharacter
