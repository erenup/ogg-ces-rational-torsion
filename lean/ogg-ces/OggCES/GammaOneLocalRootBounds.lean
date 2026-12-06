import OggCES.BadPlaceBounds
import OggCES.GammaOneLocalExpansion

/-! # Integral expansions of a root and its translation quotient at a bad prime -/

noncomputable section

namespace OggCES.J1.Cuspidal

open OggCES.J0 OggCES.J1.Fourier ModularCurve PadicDisc PowerSeries
open scoped Polynomial

private theorem tame_unit_root {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (ne : p ≠ ℓ)
    (V : Weierstrass.Series p) (v0 : constantCoeff V = 1) :
    ∃ H : Weierstrass.Series p, constantCoeff H = 1 ∧ H^ℓ = V := by
  have unit : IsUnit (ℓ : ℤ_[p]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes Fact.out Fact.out).mpr ne))
  obtain ⟨H, h0, hpow⟩ := LocalRoot.exists_root_of_isUnit ℓ (Fact.out : ℓ.Prime).pos unit V v0
  exact ⟨H.val, h0, hpow⟩

private theorem map_clearing {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (j : ℤ_[p] →+* R) {D : ℤ_[p][X]} {P : ℤ[X]}
    (h : (D : Weierstrass.Series p) ∣ map (Int.castRingHom ℤ_[p]) (PoleClearing.integralClearingForm P)) :
    map j (D : Weierstrass.Series p) ∣ map (Int.castRingHom R) (PoleClearing.integralClearingForm P) := by
  have eqn (F : PowerSeries ℤ) : map j (map (Int.castRingHom ℤ_[p]) F) = map (Int.castRingHom R) F := by ext; simp
  exact eqn _ ▸ map_dvd (map j) h

/-- A normalized root with zero Euler pattern has an integral expansion up to a nonzero scalar
after multiplication by the common clearing form. -/
theorem clear_local_root (N p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (f : (x1FunctionField N)ˣ)
    {P : ℤ[X]} (T : ClearingAt (localFourierUnit N p f) ℓ P) {G : PowerSeries ℚ}
    (hG : RationalExpansion (Fourier.fraction N f.val) G) (zero : Fourier.pattern N ℓ (.ofMul f) = 0)
    {R K : Type*} [CommRing R] [Field K] [CharZero K] (j : ℤ_[p] →+* R) (i : R →+* K)
    (inj : Function.Injective (i.comp j)) (S : PowerSeries K) (s0 : constantCoeff S = 1)
    (branch : S^ℓ = map (Rat.castHom K) G) :
    ∃ c : K, c ≠ 0 ∧ ∃ W : PowerSeries R, map (Int.castRingHom K) (PoleClearing.integralClearingForm P) * S =
      C c * map i W := by
  let z := localFourierUnit N p f
  have unit : ∃ H : Weierstrass.Series p, constantCoeff H = 1 ∧ H^ℓ = (Weierstrass.unitPart z).val := by
    by_cases eqn : p = ℓ
    · subst ℓ
      exact (EulerRoot.padic_root_iff_pattern_zero p _ (Weierstrass.constant_unitPart z)).mpr zero
    · exact tame_unit_root eqn _ (Weierstrass.constant_unitPart z)
  obtain ⟨H, h0, pow⟩ := unit
  have aux := T.toRadicalPair.clear_root (Fact.out : ℓ.Prime).pos j i inj _ S
    (normalized_at_prime N p f hG _ inj) s0 branch (map j H)
    (show j (constantCoeff H) = 1 by rw [h0, map_one]) (by rw [← map_pow, pow]) _
    (map_clearing j T.denominator_cleared)
  have eqn (F : PowerSeries ℤ) : map i (map (Int.castRingHom R) F) = map (Int.castRingHom K) F := by ext; simp
  simpa only [eqn] using aux

/-- Local factorizations sufficient for a translated root of any positive degree.
The first factor is invariant under translation by an r-th root of unity. -/
def TranslationFactors (N n r : ℕ) (hr : r ≠ 0) (f : (x1FunctionField N)ˣ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ B H : Weierstrass.Series p, constantCoeff H = 1 ∧
    (Weierstrass.unitPart (localFourierUnit N p f)).val = expand r hr B * H^n

/-- An Euler pattern supported on multiples of r supplies these factorizations
at the exponent prime and at every other residue prime. -/
theorem translationFactors_of_pattern (N ℓ r : ℕ) [Fact ℓ.Prime] (hr : r ≠ 0)
    (f : (x1FunctionField N)ˣ)
    (supported : ∀ m > 0, ¬r ∣ m → Fourier.pattern N ℓ (.ofMul f) m = 0) :
    TranslationFactors N ℓ r hr f := by
  intro p hp
  let z := localFourierUnit N p f
  let V := (Weierstrass.unitPart z).val
  show ∃ B H : Weierstrass.Series p, constantCoeff H = 1 ∧ V = expand r hr B * H^ℓ
  by_cases eqn : p = ℓ
  · subst ℓ
    obtain ⟨B, H, _, h0, eqn⟩ := EulerRoot.padic_factor_of_supported_pattern p r hr V
      (Weierstrass.constant_unitPart z) (fun k hk ↦ supported (k+1) (Nat.succ_pos _) hk)
    exact ⟨B, H, h0, eqn⟩
  · obtain ⟨H, h0, hpow⟩ := tame_unit_root eqn V (Weierstrass.constant_unitPart z)
    exact ⟨1, H, h0, by rw [map_one, one_mul, hpow]⟩

/-- Clear the translated root using the local factorization of its unit part. -/
theorem clear_local_translation_of_factors (N p ℓ r : ℕ) [Fact p.Prime] (hn : 0 < ℓ) (hr : r ≠ 0)
    (f : (x1FunctionField N)ˣ) {P : ℤ[X]} (T : ClearingAt (localFourierUnit N p f) ℓ P)
    {G : PowerSeries ℚ} (hG : RationalExpansion (Fourier.fraction N f.val) G)
    (factors : TranslationFactors N ℓ r hr f)
    {R K : Type*} [CommRing R] [Field K] [CharZero K] (j : ℤ_[p] →+* R) (i : R →+* K)
    (inj : Function.Injective (i.comp j)) (ζ : R) (phase : ζ^r = 1) (S : PowerSeries K)
    (s0 : constantCoeff S = 1) (branch : S^ℓ * map (Rat.castHom K) G = rescale (i ζ) (map (Rat.castHom K) G)) :
    let F := map (Int.castRingHom R) (PoleClearing.integralClearingForm P)
    ∃ W : PowerSeries R, map i W = map i (F * rescale ζ F) * S := by
  obtain ⟨B, H, h0, hpow⟩ := factors p
  obtain ⟨U, u0, upow⟩ := LocalRoot.translated_ratio_root j r ℓ hr ζ phase _ B H h0 hpow
  exact T.toRadicalPair.clear_translate hn j i inj _ S
    (normalized_at_prime N p f hG _ inj) ζ s0 branch U.val u0 upow _
    (map_clearing j T.numerator_cleared) (map_clearing j T.denominator_cleared)

/-- For the translation quotient only the vanishing of the Euler pattern away from multiples
of the translation denominator is needed. The same integral clearing form works. -/
theorem clear_local_translation (N p ℓ r : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hr : r ≠ 0)
    (f : (x1FunctionField N)ˣ) {P : ℤ[X]} (T : ClearingAt (localFourierUnit N p f) ℓ P)
    {G : PowerSeries ℚ} (hG : RationalExpansion (Fourier.fraction N f.val) G)
    (supported : ∀ m > 0, ¬r ∣ m → Fourier.pattern N ℓ (.ofMul f) m = 0)
    {R K : Type*} [CommRing R] [Field K] [CharZero K] (j : ℤ_[p] →+* R) (i : R →+* K)
    (inj : Function.Injective (i.comp j)) (ζ : R) (phase : ζ^r = 1) (S : PowerSeries K)
    (s0 : constantCoeff S = 1) (branch : S^ℓ * map (Rat.castHom K) G = rescale (i ζ) (map (Rat.castHom K) G)) :
    let F := map (Int.castRingHom R) (PoleClearing.integralClearingForm P)
    ∃ W : PowerSeries R, map i W = map i (F * rescale ζ F) * S := by
  exact clear_local_translation_of_factors N p ℓ r (Fact.out : ℓ.Prime).pos hr f T hG
    (translationFactors_of_pattern N ℓ r hr f supported) j i inj ζ phase S s0 branch

end OggCES.J1.Cuspidal
