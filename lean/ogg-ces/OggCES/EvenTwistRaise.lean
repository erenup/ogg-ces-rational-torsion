import OggCES.EvenUTwoTower

/-! # Raising the level of a twisted function

A twisted function `f · v` at level `N` is the same element of the congruence tower as
the twisted function with the pulled-back rational factor and the eta exponents
extended by zero, at any multiple `N'` of `N`; the binary pattern is unchanged. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function UpperHalfPlane CongruenceFourier CubicCharacter CubicDescent IntegralFourier PadicDisc

/-- Eta exponents extended by zero from the divisors of `N`. -/
def extendExponent (N : ℕ) (c : ℕ → ℤ) (d : ℕ) : ℤ := if d ∣ N then c d else 0

private theorem filter_divisors_dvd {N N' : ℕ} (n'p : 0 < N') (lev : N ∣ N') :
    N'.divisors.filter (· ∣ N) = N.divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h, fun e ↦ by subst e; exact (Nat.pos_iff_ne_zero.mp n'p) (Nat.eq_zero_of_zero_dvd lev)⟩
  · rintro ⟨h, hN⟩
    exact ⟨⟨h.trans lev, n'p.ne'⟩, h⟩

theorem extendExponent_weight {N N' : ℕ} (n'p : 0 < N') (lev : N ∣ N') {c : ℕ → ℤ}
    (w : ∑ d ∈ N.divisors, c d = 0) : ∑ d ∈ N'.divisors, extendExponent N c d = 0 := by
  unfold extendExponent
  rw [← Finset.sum_filter, filter_divisors_dvd n'p lev, w]

theorem etaTwist_extend {N N' : ℕ} (n'p : 0 < N') (lev : N ∣ N') (c : ℕ → ℤ) (z : ℍ) :
    etaTwist N' (extendExponent N c) z = etaTwist N c z := by
  change ∏ d ∈ N'.divisors, ModularForm.eta ((d:ℂ)*(z:ℂ))^(3*extendExponent N c d) =
    ∏ d ∈ N.divisors, ModularForm.eta ((d:ℂ)*(z:ℂ))^(3*c d)
  rw [← filter_divisors_dvd n'p lev, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro d _
  unfold extendExponent
  split_ifs <;> simp

theorem twistPattern_extend {N N' : ℕ} (np : 0 < N) (n'p : 0 < N') (lev : N ∣ N') {c : ℕ → ℤ}
    (w : ∑ d ∈ N.divisors, c d = 0) :
    twistPattern N' (extendExponent N c) = twistPattern N c := by
  funext n
  rw [twistPattern_gcd n'p _ (extendExponent_weight n'p lev w), twistPattern_gcd np c w]
  congr 1
  unfold extendExponent
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h, hz⟩, hN⟩
    exact ⟨Nat.dvd_gcd (h.trans (Nat.gcd_dvd_left _ _)) hN, (Nat.gcd_pos_of_pos_right n np).ne'⟩
  · rintro ⟨h, _⟩
    exact ⟨⟨Nat.dvd_gcd (h.trans (Nat.gcd_dvd_left _ _)) ((h.trans (Nat.gcd_dvd_right _ _)).trans lev),
      (Nat.gcd_pos_of_pos_right n n'p).ne'⟩, h.trans (Nat.gcd_dvd_right _ _)⟩

/-- A twisted function viewed at a multiple of its level. -/
theorem twisted_raise {N N' : ℕ} (np : 0 < N) (n'p : 0 < N') (lev : N ∣ N') (f : Functions N)
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    InteriorMultiple 2 (Forgetful.pullFunctions lev f) ∧
      etaTwistedFunction n'p (Forgetful.pullFunctions lev f) (extendExponent N c)
          (extendExponent_weight n'p lev w) = etaTwistedFunction np f c w ∧
      rationalFourierPattern 2 N' (Forgetful.pullFunctions lev f) + twistPattern N' (extendExponent N c) =
        rationalFourierPattern 2 N f + twistPattern N c := by
  refine ⟨fun z ↦ by simpa only [fieldEmbedding_pullFunctions] using inside z, ?_, ?_⟩
  · unfold etaTwistedFunction
    rw [fieldEmbedding_pullFunctions]
    exact congrArg (fun t : tower ↦ fieldEmbedding N f.toMul.val * t)
      (TowerGenerator.value_eq_of_function_eq
        (etaTwistGenerator n'p (extendExponent N c) (extendExponent_weight n'p lev w))
        (etaTwistGenerator np c w) (funext (etaTwist_extend n'p lev c)))
  · rw [pattern_forget, twistPattern_extend np n'p lev w]

end OggCES.J0.DyadicCharacter
