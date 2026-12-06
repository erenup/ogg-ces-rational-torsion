import OggCES.GammaOneBadPlaceClearing
import OggCES.GammaOneLocalRootBounds

/-! # Simultaneous bad-place bounds for the root and the translation quotient on X₁ -/

noncomputable section

namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J0 OggCES.J1.Fourier PadicDisc PowerSeries
open scoped Polynomial

/-- For an actual X₁ function with divisible open divisor, a single rational expansion and
one integer polynomial work over every member of any given finite family of local fields.
The root uses the zero Euler pattern, and its translation quotient uses the supported pattern. -/
theorem bad_place_root_bounds (N ℓ r : ℕ) [NeZero N] [Fact ℓ.Prime] (hr : r ≠ 0)
    (f : (x1FunctionField N)ˣ) (orders : ∀ v : GeometricPlace N,
      0 ≤ v.ord (geometricJ N) → (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ a, Fact (p a).Prime]
    (R K : ι → Type*) [∀ a, CommRing (R a)] [∀ a, Field (K a)] [∀ a, CharZero (K a)]
    (j : ∀ a, ℤ_[p a] →+* R a) (i : ∀ a, R a →+* K a)
    (inj : ∀ a, Function.Injective ((i a).comp (j a))) (A : ℤ[X]) (ha : A ≠ 0) :
    ∃ (G : PowerSeries ℚ) (P : ℤ[X]), RationalExpansion (Fourier.fraction N f.val) G ∧ P ≠ 0 ∧ A ∣ P ∧
      (Fourier.pattern N ℓ (.ofMul f) = 0 → ∀ a (S : PowerSeries (K a)), constantCoeff S = 1 →
        S^ℓ = map (Rat.castHom (K a)) G → ∃ c : K a, c ≠ 0 ∧ ∃ W : PowerSeries (R a),
          map (Int.castRingHom (K a)) (PoleClearing.integralClearingForm P) * S = C c * map (i a) W) ∧
      ((∀ m > 0, ¬r ∣ m → Fourier.pattern N ℓ (.ofMul f) m = 0) →
        ∀ a (ζ : R a), ζ^r = 1 → ∀ S : PowerSeries (K a), constantCoeff S = 1 →
          S^ℓ * map (Rat.castHom (K a)) G = rescale (i a ζ) (map (Rat.castHom (K a)) G) →
          let F := map (Int.castRingHom (R a)) (PoleClearing.integralClearingForm P)
          ∃ W : PowerSeries (R a), map (i a) W = map (i a) (F * rescale ζ F) * S) := by
  obtain ⟨G, hG⟩ := exists_rational_expansion (Fourier.fraction N f.val) ((map_ne_zero _).mpr f.ne_zero)
  obtain ⟨P, hp, hAP, family⟩ := clearing_at_bad_primes N f (Fact.out : ℓ.Prime).pos orders p A ha
  refine ⟨G, P, hG, hp, hAP, ?_, ?_⟩
  · intro zero a S s0 branch
    exact clear_local_root N (p a) ℓ f (family a).some hG zero (j a) (i a) (inj a) S s0 branch
  · intro support a ζ hz S s0 branch
    exact clear_local_translation N (p a) ℓ r hr f (family a).some hG support (j a) (i a) (inj a)
      ζ hz S s0 branch

end OggCES.J1.Cuspidal
