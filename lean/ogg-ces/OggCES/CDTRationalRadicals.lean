import OggCES.CDTIntegerTheorem
import OggCES.RootCDTAssembly

/-! The ordinary radical and the translated radical of a rational modular
function in their congruence Fourier fields. -/

section

namespace OggCES.J0.PadicDisc

open UpperHalfPlane
open scoped Topology

/-- Under the respective Fourier support conditions, each chosen radical
belongs to a congruence function field and satisfies its exact field equation. -/
theorem rational_radicals_in_congruence_fields {N ℓ r : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (hr : 0 < r) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F)),
        (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0 →
          R.inField ∧ R.fieldEquation) ∧
        ((∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) m = 0) →
          T.inField ∧ T.fieldEquation) := by
  obtain ⟨F, mer, repr, R, T, ordinary, translated⟩ := congruence_roots_of_rational_divisor
    (fun E _ ↦ OggCES.CDT.WeakFields.numberFieldCDT E.val) hn hr x nx divisor
  exact ⟨F, mer, repr, R, T, fun h ↦ ⟨ordinary h, R.inField_equation (ordinary h)⟩,
    fun h ↦ ⟨translated h, T.inField_equation (translated h)⟩⟩

end OggCES.J0.PadicDisc
