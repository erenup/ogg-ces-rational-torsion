import OggCES.CDTRationalRadicals
import OggCES.UpstreamTorsionDiscOrders

/-!
# Congruence roots of functions representing rational primary torsion

The rational divisor representing a fixed point of the modular Jacobian
provides the order divisibility needed to apply the number-field unbounded
denominators theorem to the ordinary root and the root of the translated quotient.
-/

section

noncomputable section

namespace OggCES.J0.UpstreamModular

open CompactChart CompactWeil GlobalTate NormalizedCharts PadicDisc UpperHalfPlane
open scoped Topology

variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N

/-- For an actual rational primary torsion point, one rational Fourier function
cuts out its principal multiple. For each positive translation width, the two
pattern conditions give exact root equations in congruence function fields. -/
theorem exists_congruence_roots_of_rational_primary {ℓ : ℕ} [Fact ℓ.Prime]
    (x : rationalJZero N) (a : ℕ) (kill : ℓ ^ (a + 1) • x = 0) :
    ∃ D : degreeZero ℚ N hn,
      (QuotientAddGroup.mk' (principal ℚ N hn).range) D.val = (rationalJacobianEquiv N x).val ∧
      ∃ u : (field ℚ N hn)ˣ, fourierPrincipal ℚ N hn (Additive.ofMul u) = ℓ ^ (a + 1) • D.val ∧
        ∃ (f : IntegralFourier.jField N) (hf : f.val ≠ 0), FourierDivisor.function hn f = u.val ∧
          ∀ r : ℕ, 0 < r →
            ∃ (F : ℂ → ℂ) (mer : MeromorphicOn F {z | 0 < z.im}),
              (∀ z : ℍ, ComplexFourier.rationalRealization (Nat.pos_of_ne_zero hn) z u.val =
                DiscCenter.germOf (z : ℂ) F (mer _ z.im_pos)) ∧
              ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F)),
                (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ f hf)) = 0 →
                  R.inField ∧ R.fieldEquation) ∧
                ((∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ f hf)) m = 0) →
                  T.inField ∧ T.fieldEquation) := by
  obtain ⟨D, rep, u, divu, f, hf, ef, orders⟩ :=
    exists_torsion_representative_open_orders N x (ℓ ^ (a + 1)) kill
  have mult : (ℓ : ℤ) ∣ ((ℓ ^ (a + 1) : ℕ) : ℤ) := by
    exact_mod_cast (dvd_pow_self ℓ (Nat.succ_ne_zero a))
  refine ⟨D, rep, u, divu, f, hf, ef, ?_⟩
  intro r hr
  rw [← ef]
  exact rational_radicals_in_congruence_fields (Nat.pos_of_ne_zero hn) hr f hf
    (fun w ↦ mult.trans (orders w))

end OggCES.J0.UpstreamModular
