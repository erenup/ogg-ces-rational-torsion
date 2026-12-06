import OggCES.EvenTwistTranslationRoot
import OggCES.DyadicTwistedSupportedPatterns

/-! # Lemma D2 with an arbitrary lower level

The paper proves Lemma D2 (descent along `z ↦ rz` at an odd prime `r ∥ N`) for odd
lower level `M` and remarks (Lemmas D2', D2four) that Steps 1–4 and 6 do not use the
parity of `M`; Step 5 uses the rational-eigenfunction lemma at level `M`.
Here Step 5 is the hypothesis `RatEig M`, Steps 1–4 are the level-general
`supported_twist_translation_square_all` and `rational_dilation_of_translation_square`,
and Step 6 is proved at every level from the square criterion
`etaTwisted_pattern_zero_of_square`. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function UpperHalfPlane WithZero CongruenceFourier CongruenceSubgroup CubicCharacter CubicDescent
  DyadicCohomology IntegralFourier FourierDivisor PadicDisc LargePrime

/-! ### Dilation of eta exponents -/

/-- Exponents of the eta product `z ↦ v(rz)` when `v` has exponents `e`. -/
def dilateExponent (r : ℕ) (e : ℕ → ℤ) (d : ℕ) : ℤ := if r ∣ d then e (d / r) else 0

private theorem filter_divisors_dilate {r M : ℕ} (rp : 0 < r) (mp : 0 < M) :
    (r*M).divisors.filter (r ∣ ·) =
      M.divisors.map ⟨(r * ·), fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left rp h⟩ := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_map]
  constructor
  · rintro ⟨⟨hd, _⟩, ⟨k, rfl⟩⟩
    exact ⟨k, ⟨(Nat.mul_dvd_mul_iff_left rp).mp hd, mp.ne'⟩, rfl⟩
  · rintro ⟨k, ⟨hk, _⟩, rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left r hk, (Nat.mul_pos rp mp).ne'⟩, dvd_mul_right r k⟩

theorem sum_dilate {β : Type*} [AddCommMonoid β] {r M : ℕ} (rp : 0 < r) (mp : 0 < M) (φ : ℕ → β) :
    ∑ d ∈ (r*M).divisors, (if r ∣ d then φ (d / r) else 0) = ∑ d ∈ M.divisors, φ d := by
  rw [← Finset.sum_filter, filter_divisors_dilate rp mp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro d _
  change φ (r*d/r) = φ d
  rw [Nat.mul_div_cancel_left d rp]

theorem dilateExponent_weight {r M : ℕ} (rp : 0 < r) (mp : 0 < M) {e : ℕ → ℤ}
    (w : ∑ d ∈ M.divisors, e d = 0) : ∑ d ∈ (r*M).divisors, dilateExponent r e d = 0 := by
  unfold dilateExponent
  rw [sum_dilate rp mp]
  exact w

theorem etaTwist_dilateExponent {r M : ℕ} (rp : 0 < r) (mp : 0 < M) (e : ℕ → ℤ) (z : ℍ) :
    etaTwist (r*M) (dilateExponent r e) z = etaTwist M e (dilatePoint r rp z) := by
  change ∏ d ∈ (r*M).divisors, ModularForm.eta ((d:ℂ)*(z:ℂ))^(3*dilateExponent r e d) =
    ∏ d ∈ M.divisors, ModularForm.eta ((d:ℂ)*((r:ℂ)*(z:ℂ)))^(3*e d)
  have each : ∀ d ∈ (r*M).divisors, ModularForm.eta ((d:ℂ)*(z:ℂ))^(3*dilateExponent r e d) =
      if r ∣ d then ModularForm.eta ((d:ℂ)*(z:ℂ))^(3*e (d/r)) else 1 := by
    intro d _
    unfold dilateExponent
    split_ifs <;> simp
  rw [Finset.prod_congr rfl each, ← Finset.prod_filter, filter_divisors_dilate rp mp, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro d _
  change ModularForm.eta ((↑(r*d) : ℂ)*(z : ℂ))^(3*e (r*d/r)) =
    ModularForm.eta ((d : ℂ)*((r : ℂ)*(z : ℂ)))^(3*e d)
  rw [Nat.mul_div_cancel_left d rp]
  congr 2
  push_cast
  ring

theorem etaExponent_dilateExponent {r M : ℕ} (rp : 0 < r) (mp : 0 < M) (e : ℕ → ℤ) (n : ℕ) :
    etaExponent (r*M) (dilateExponent r e) n =
      ∑ d ∈ M.divisors, if r*d ∣ n then e d else 0 := by
  unfold etaExponent
  rw [Finset.sum_filter, ← sum_dilate rp mp]
  apply Finset.sum_congr rfl
  intro d _
  unfold dilateExponent
  by_cases h : r ∣ d
  · obtain ⟨k, rfl⟩ := h
    simp [Nat.mul_div_cancel_left k rp]
  · simp [h]

theorem twistPattern_dilateExponent {r M : ℕ} (rp : 0 < r) (mp : 0 < M) (e : ℕ → ℤ) :
    twistPattern (r*M) (dilateExponent r e) = patternB r (twistPattern M e) := by
  funext n
  cases n with
  | zero =>
    have z1 : twistPattern (r*M) (dilateExponent r e) 0 = 0 := by simp [twistPattern, EulerRoot.pattern]
    have z2 : twistPattern M e 0 = 0 := by simp [twistPattern, EulerRoot.pattern]
    rw [z1, patternB, if_pos (dvd_zero r), Nat.zero_div, z2]
  | succ n =>
    rw [twistPattern_succ, etaExponent_dilateExponent rp mp, patternB]
    by_cases h : r ∣ n+1
    · obtain ⟨m, hm⟩ := h
      have mpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hm; omega
        · exact h0
      obtain ⟨m', rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
      rw [if_pos ⟨_, hm⟩, hm, Nat.mul_div_cancel_left _ rp, twistPattern_succ]
      congr 1
      unfold etaExponent
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      simp only [Nat.mul_dvd_mul_iff_left rp]
    · rw [if_neg h]
      have zero : ∑ d ∈ M.divisors, (if r*d ∣ n+1 then e d else 0) = 0 :=
        Finset.sum_eq_zero fun d _ ↦ if_neg fun hd ↦ h ((dvd_mul_right r d).trans hd)
      rw [zero]
      simp

theorem towerMultiply_etaTwistGenerator {r M : ℕ} (rp : 0 < r) (mp : 0 < M) (e : ℕ → ℤ)
    (w : ∑ d ∈ M.divisors, e d = 0) :
    towerMultiply rp (etaTwistGenerator mp e w).value =
      (etaTwistGenerator (Nat.mul_pos rp mp) (dilateExponent r e) (dilateExponent_weight rp mp w)).value := by
  rw [towerMultiply_generator]
  apply TowerGenerator.value_eq_of_function_eq
  rw [TowerGenerator.multiply_function]
  funext z
  exact (etaTwist_dilateExponent rp mp e z).symm

theorem etaTwistGenerator_add {N : ℕ} (np : 0 < N) (a b : ℕ → ℤ)
    (ha : ∑ d ∈ N.divisors, a d = 0) (hb : ∑ d ∈ N.divisors, b d = 0) :
    (etaTwistGenerator np (a+b) (twistWeight_add ha hb)).value =
      (etaTwistGenerator np a ha).value * (etaTwistGenerator np b hb).value := by
  let z : ℍ := ⟨Complex.I, by simp⟩
  apply (interiorGerm z).injective
  rw [map_mul, interiorGerm_generator, interiorGerm_generator, interiorGerm_generator]
  apply Subtype.ext
  exact Filter.Germ.coe_eq.mpr (.of_forall fun q ↦ etaTwist_add N a b (ofComplex q))

theorem etaTwistGenerator_congr {N : ℕ} (np : 0 < N) {a b : ℕ → ℤ} (h : a = b)
    (ha : ∑ d ∈ N.divisors, a d = 0) (hb : ∑ d ∈ N.divisors, b d = 0) :
    (etaTwistGenerator np a ha).value = (etaTwistGenerator np b hb).value := by
  subst h
  rfl

theorem etaTwistGenerator_sub {N : ℕ} (np : 0 < N) (a b : ℕ → ℤ)
    (ha : ∑ d ∈ N.divisors, a d = 0) (hb : ∑ d ∈ N.divisors, b d = 0)
    (hab : ∑ d ∈ N.divisors, (a-b) d = 0) :
    (etaTwistGenerator np (a-b) hab).value =
      (etaTwistGenerator np a ha).value / (etaTwistGenerator np b hb).value := by
  rw [eq_div_iff (etaTwistGenerator_ne_zero np b hb), ← etaTwistGenerator_add]
  exact etaTwistGenerator_congr np (sub_add_cancel a b) _ _

theorem towerMultiply_etaTwistedFunction {r M : ℕ} (rp : 0 < r) (mp : 0 < M)
    (h : Functions M) (e : ℕ → ℤ) (we : ∑ d ∈ M.divisors, e d = 0) :
    towerMultiply rp (etaTwistedFunction mp h e we) =
      fieldEmbedding (r*M) (dilatedUnit rp (dvd_refl (r*M)) h).toMul.val *
        (etaTwistGenerator (Nat.mul_pos rp mp) (dilateExponent r e) (dilateExponent_weight rp mp we)).value := by
  have hH : towerMultiply rp (fieldEmbedding M h.toMul.val) =
      fieldEmbedding (r*M) (dilatedUnit rp (dvd_refl (r*M)) h).toMul.val :=
    multiply_degeneracy rp (dvd_refl (r*M)) h.toMul.val
  unfold etaTwistedFunction
  rw [map_mul, hH, towerMultiply_etaTwistGenerator rp mp e we]

theorem etaTwistedFunction_sub_div {N : ℕ} (np : 0 < N) (f H : Functions N) (c e' : ℕ → ℤ)
    (wc : ∑ d ∈ N.divisors, c d = 0) (we' : ∑ d ∈ N.divisors, e' d = 0)
    (wd : ∑ d ∈ N.divisors, (c - e') d = 0) :
    etaTwistedFunction np (f - H) (c - e') wd =
      etaTwistedFunction np f c wc / (fieldEmbedding N H.toMul.val * (etaTwistGenerator np e' we').value) := by
  unfold etaTwistedFunction
  rw [etaTwistGenerator_sub np c e' wc we' wd, toMul_sub, Units.val_div_eq_div_val, map_div₀,
    div_mul_div_comm]

private theorem dilation_square_quotient {r M : ℕ} (rp : 0 < r) (mp : 0 < M)
    (f : Functions (r*M)) (h : Functions M) (c e : ℕ → ℤ)
    (wc : ∑ d ∈ (r*M).divisors, c d = 0) (we : ∑ d ∈ M.divisors, e d = 0) {k : tower}
    (fac : etaTwistedFunction (Nat.mul_pos rp mp) f c wc =
      towerMultiply rp (etaTwistedFunction mp h e we) * k^2)
    (we' : ∑ d ∈ (r*M).divisors, dilateExponent r e d = 0)
    (wd : ∑ d ∈ (r*M).divisors, (c - dilateExponent r e) d = 0) :
    k^2 = etaTwistedFunction (Nat.mul_pos rp mp) (f - dilatedUnit rp (dvd_refl (r*M)) h)
      (c - dilateExponent r e) wd := by
  have nH : fieldEmbedding (r*M) (dilatedUnit rp (dvd_refl (r*M)) h).toMul.val ≠ 0 :=
    (map_ne_zero _).mpr (dilatedUnit rp (dvd_refl (r*M)) h).toMul.ne_zero
  have nE := etaTwistGenerator_ne_zero (Nat.mul_pos rp mp) (dilateExponent r e) we'
  rw [etaTwistedFunction_sub_div (Nat.mul_pos rp mp) f _ c _ wc we' wd, fac,
    towerMultiply_etaTwistedFunction rp mp h e we]
  rw [mul_div_cancel_left₀ _ (mul_ne_zero nH nE)]

private theorem dilation_pattern_of_quotient {r M : ℕ} (rp : 0 < r) (mp : 0 < M)
    (f : Functions (r*M)) (h : Functions M) (c e : ℕ → ℤ)
    (wd : ∑ d ∈ (r*M).divisors, (c - dilateExponent r e) d = 0) {k : tower}
    (key : k^2 = etaTwistedFunction (Nat.mul_pos rp mp) (f - dilatedUnit rp (dvd_refl (r*M)) h)
      (c - dilateExponent r e) wd) :
    rationalFourierPattern 2 (r*M) f + twistPattern (r*M) c =
      patternB r (rationalFourierPattern 2 M h + twistPattern M e) := by
  have zero := etaTwisted_pattern_zero_of_square (Nat.mul_pos rp mp)
    (f - dilatedUnit rp (dvd_refl (r*M)) h) (c - dilateExponent r e) wd key
  have pH : rationalFourierPattern 2 (r*M) (dilatedUnit rp (dvd_refl (r*M)) h) =
      patternB r (rationalFourierPattern 2 M h) :=
    funext fun n ↦ rational_pattern_dilated_unit rp (dvd_refl (r*M)) h n
  rw [map_sub, twistPattern_sub, twistPattern_dilateExponent rp mp, pH] at zero
  rw [binary_patternB_add]
  exact eq_of_sub_eq_zero (by rw [← zero]; abel)

/-- Step 6 of Lemma D2 at every level. -/
theorem twisted_dilation_pattern_of_square_all {r M : ℕ} (rp : 0 < r) (mp : 0 < M)
    (f : Functions (r*M)) (h : Functions M) (c e : ℕ → ℤ)
    (wc : ∑ d ∈ (r*M).divisors, c d = 0) (we : ∑ d ∈ M.divisors, e d = 0) {k : tower}
    (fac : etaTwistedFunction (Nat.mul_pos rp mp) f c wc =
      towerMultiply rp (etaTwistedFunction mp h e we) * k^2) :
    rationalFourierPattern 2 (r*M) f + twistPattern (r*M) c =
      patternB r (rationalFourierPattern 2 M h + twistPattern M e) := by
  have we' := dilateExponent_weight rp mp we
  have wd : ∑ d ∈ (r*M).divisors, (c - dilateExponent r e) d = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, wc, we', sub_zero]
  exact dilation_pattern_of_quotient rp mp f h c e wd
    (dilation_square_quotient rp mp f h c e wc we fac we' wd)

/-! ### Step 5 as a hypothesis, and Lemma D2 at every level -/

/-- The conclusion of the paper's rational-eigenfunction lemma at level `M`
(Lemma rateig for odd `M`, rateig2M for `M ≡ 2 mod 4`, rateig4 for `4 ∣ M`). -/
def RatEig (M : ℕ) : Prop :=
  ∀ (mp : 0 < M) (x : tower) (k : ℕ), x ≠ 0 → (∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ x.val = x.val) →
    x^(2^k) ∈ slashFixed (Gamma0 M) → (∀ z : ℍ, (2:ℤ) ∣ -log (towerValuation z x)) →
    ∃ (c : ℕ → ℤ) (w : ∑ d ∈ M.divisors, c d = 0) (f : Functions M),
      InteriorMultiple 2 f ∧ x = etaTwistedFunction mp f c w

theorem ratEig_of_odd {M : ℕ} (odd : Odd M) : RatEig M := fun mp x _ nx rat fixed even ↦
  even_dyadic_eigenfunction_is_eta_twist mp odd x nx rat fixed even

/-- Even analytic orders pass to the lower eigenfunction (all-level form of
`lower_eigen_even_orders`). -/
theorem lower_eigen_even_orders_all {r N : ℕ} (rp : 0 < r) (np : 0 < N)
    (f : Functions N) (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    {v k : tower} (nv : v ≠ 0) (nk : k ≠ 0)
    (fac : etaTwistedFunction np f c w = towerMultiply rp v * k^2) :
    ∀ z : ℍ, (2 : ℤ) ∣ -log (towerValuation z v) := by
  let a := etaTwistedFunction np f c w
  have d : towerDivide rp a = v * (towerDivide rp k)^2 := by
    rw [show a = etaTwistedFunction np f c w from rfl, fac, map_mul, towerDivide_multiply, map_pow]
  intro z
  have ev : (2 : ℤ) ∣ -log (towerValuation (dividePoint rp z) a) := by
    simpa only [a, etaTwistedFunction, map_mul, etaTwistGenerator_valuation, mul_one, Nat.cast_ofNat]
      using inside (dividePoint rp z)
  have nk' := (map_ne_zero (towerDivide rp)).mpr nk
  rw [← towerValuation_divide rp, d, map_mul, map_pow,
    log_mul ((map_ne_zero _).mpr nv) (pow_ne_zero _ ((map_ne_zero _).mpr nk')),
    log_pow, nsmul_eq_mul] at ev
  obtain ⟨l, hl⟩ := ev
  rw [Nat.cast_ofNat] at hl
  exact ⟨l + log (towerValuation z (towerDivide rp k)), by linarith only [hl]⟩

/-- Lemma D2 (and D2', D2four) for an arbitrary lower level `M`, given Step 5 there. -/
theorem dyadic_twisted_descent_all {r M : ℕ} [hp : Fact r.Prime] (orr : Odd r)
    (mp : 0 < M) (cop : r.Coprime M) (rat : RatEig M) (f : Functions (r*M))
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ (r*M).divisors, c d = 0)
    (support : ∀ n > 0, ¬ r ∣ n → rationalFourierPattern 2 (r*M) f n + twistPattern (r*M) c n = 0) :
    ∃ (e : ℕ → ℤ) (_ : ∑ d ∈ M.divisors, e d = 0) (h : Functions M),
      InteriorMultiple 2 h ∧
      rationalFourierPattern 2 (r*M) f + twistPattern (r*M) c =
        patternB r (rationalFourierPattern 2 M h + twistPattern M e) := by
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
  obtain ⟨e, we, h, ih, shape⟩ := rat mp v j nv ratv fixed even
  rw [shape] at fac
  exact ⟨e, we, h, ih, twisted_dilation_pattern_of_square_all rp mp f h c e w we fac⟩

/-- Step 2(c) of the inductions at every level: descent of a pattern supported on the
multiples of an odd prime `r`, by the field norm if `r ∣ M` and by Lemma D2 otherwise. -/
theorem TwistedPatternAt.descend_supported_all {M r : ℕ} [pr : Fact r.Prime] (mp : 0 < M)
    (odd : Odd r) (rat : RatEig M) {e : ℕ → ZMod 2} (he : TwistedPatternAt (r*M) e)
    (support : ∀ n, ¬r ∣ n → e n = 0) :
    ∃ t : ℕ → ZMod 2, TwistedPatternAt M t ∧ e = patternB r t := by
  by_cases bad : r ∣ M
  · exact ⟨patternU r e, he.norm mp bad, binary_supported_norm_dilate pr.out.pos odd e support⟩
  · obtain ⟨f, c, inside, w, rfl⟩ := he
    obtain ⟨b, wb, h, ih, pat⟩ :=
      dyadic_twisted_descent_all odd mp (pr.out.coprime_iff_not_dvd.mpr bad) rat f inside c w
        (fun n _ ↦ support n)
    exact ⟨_, ⟨h, b, ih, wb, rfl⟩, pat⟩

end OggCES.J0.DyadicCharacter
