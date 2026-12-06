import OggCES.DyadicRationalDilationFactors
import OggCES.DyadicRationalDilationDescent
import OggCES.DyadicSupportedTwistRoot

/-! # Lemma D2: rational twisted descent at an odd prime dividing the level exactly once -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open CongruenceFourier CongruenceSubgroup CubicCharacter CubicDescent DyadicCharacter
  IntegralFourier PadicDisc
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

theorem twisted_value_galois {N : ℕ} (np : 0 < N) (odd : Odd N) (f : Functions N)
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) (σ : GalQ) :
    towerGalois σ (twistedValue np odd f c w) = twistedValue np odd f c w := by
  have first := ((gammaZero_rational_fixed np (fieldEmbedding N f.toMul.val)).mpr ⟨f.toMul.val, rfl⟩).2 σ
  have second := twistGenerator_fixed np odd c w (complexLift σ).toRingEquiv
  apply Subtype.ext
  rw [towerGalois_val]
  change coefficientEquiv _ ((fieldEmbedding N f.toMul.val).val * (twistGenerator np odd c w).value.val) = _
  rw [map_mul, first, second]
  rfl

theorem twisted_value_slashes {N : ℕ} (np : 0 < N) (odd : Odd N) (f : Functions N)
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) (g) (hg : g ∈ Gamma0 N) :
    ∃ a : Mu, modularSlash g (twistedValue np odd f c w) = (towerMu a).val * twistedValue np odd f c w := by
  let t : Gamma0 N := ⟨g, hg⟩
  let a : Mu := ⟨twistCharacter N c t, 2, twistCharacter_four c t⟩
  have eqn : (constantGenerator (twistScalar c t)).value = (towerMu a).val :=
    Subtype.ext ((constantGenerator_val _).trans (towerMu_expansion a).symm)
  have first := (rationalFixedEmbedding N f.toMul.val).property g hg
  change modularSlash g (fieldEmbedding N f.toMul.val) = fieldEmbedding N f.toMul.val at first
  refine ⟨a, ?_⟩
  rw [twistedValue, map_mul, first, twistGenerator_slash np odd c w t, eqn]
  ac_rfl

/-- If the mod-two Euler exponents of an upper twisted function are supported on the
multiples of an exactly dividing prime, it descends to a twisted function with even
interior orders. The equality holds in the full Fourier tower and at every exponent. -/
theorem dyadic_twisted_descent {r M : ℕ} [hp : Fact r.Prime] (orr : Odd r)
    (mp : 0 < M) (odd : Odd M) (cop : r.Coprime M) (f : Functions (r*M))
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ (r*M).divisors, c d = 0)
    (support : ∀ n > 0, ¬ r ∣ n → rationalFourierPattern 2 (r*M) f n + twistPattern (r*M) c n = 0) :
    ∃ (e : ℕ → ℤ) (we : ∑ d ∈ M.divisors, e d = 0) (h : Functions M) (k : tower),
      InteriorMultiple 2 h ∧ k ≠ 0 ∧
      twistedValue (Nat.mul_pos hp.out.pos mp) (orr.mul odd) f c w =
        towerMultiply hp.out.pos (twistedValue mp odd h e we)*k^2 ∧
      rationalFourierPattern 2 (r*M) f + twistPattern (r*M) c =
        patternB r (rationalFourierPattern 2 M h + twistPattern M e) ∧
      (∀ σ : GalQ, towerGalois σ k = k) := by
  let np := Nat.mul_pos hp.out.pos mp
  let od := orr.mul odd
  let a := twistedValue np od f c w
  have root := supported_twist_translation_square hp.out.pos orr np od f inside c w support
  obtain ⟨v, k, θ, nv, nk, fac, law, rat, fix⟩ :=
    rational_dilation_of_translation_square orr mp cop a (twisted_value_ne_zero np od f c w)
      (twisted_value_galois np od f c w) (twisted_value_slashes np od f c w) root
  obtain ⟨e, we, h, ih, split, pat⟩ :=
    twisted_descent_of_rational_eigenfactor hp.out.pos orr mp odd f inside c w nv nk θ fac law rat
  exact ⟨e, we, h, k, ih, nk, split, pat, fix⟩

end OggCES.J0.DyadicCohomology

