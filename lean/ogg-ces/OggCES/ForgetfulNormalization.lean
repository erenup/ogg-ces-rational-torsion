import OggCES.FourierDivisorToDisc
/-!
# Forgetting part of the level on the normalized affine line

The inclusion of Fourier fields extends to a finite map of their integral
closures over the polynomial ring in the modular invariant.
-/


section
noncomputable section

set_option maxHeartbeats 1200000

namespace OggCES.J0.Forgetful

open IsDedekindDomain Polynomial WithZero
open scoped Polynomial RatFunc

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable {M N : ℕ} (hm : M ≠ 0) (hn : N ≠ 0) (h : M ∣ N)

local notation "Km" => GlobalTate.field ℚ M hm
local notation "Kn" => GlobalTate.field ℚ N hn
local notation "Rm" => GlobalTate.affineRing ℚ M hm
local notation "Rn" => GlobalTate.affineRing ℚ N hn

include h in
theorem field_le : GlobalTate.field ℚ M hm ≤ GlobalTate.field ℚ N hn := by
  change (JFourier.generatedField ℚ M hm).toSubfield ≤ (JFourier.generatedField ℚ N hn).toSubfield
  rw [← JFourier.jField_image M hm, ← JFourier.jField_image N hn]
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,IntegralFourier.jField_mono h ha,rfl⟩

/-- The inclusion fixing the Fourier parameter and the j-coordinate. -/
def inclusion : Km →+* Kn := Subfield.inclusion (show (Km).toSubfield ≤ (Kn).toSubfield from field_le hm hn h)

theorem polynomial_compat :
    (inclusion hm hn h).comp (GlobalTate.polynomialBase ℚ M hm) =
      GlobalTate.polynomialBase ℚ N hn := by
  exact RingHom.ext fun _ ↦ Subtype.ext rfl

theorem rational_compat (x : RatFunc ℚ) :
    inclusion hm hn h (GlobalTate.rationalBase ℚ M hm x) = GlobalTate.rationalBase ℚ N hn x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective ℚ[X] x
  simp only [map_div₀]
  exact congrArg₂ (· / ·) (RingHom.congr_fun (polynomial_compat hm hn h) a)
    (RingHom.congr_fun (polynomial_compat hm hn h) b)

def polyInclusion : Km →ₐ[ℚ[X]] Kn :=
  { (inclusion hm hn h) with commutes' := RingHom.congr_fun (polynomial_compat hm hn h) }

/-- The regular pullback on the integral closures of the affine j-line. -/
def affineInclusion : Rm →ₐ[ℚ[X]] Rn := (polyInclusion hm hn h).mapIntegralClosure

theorem finite_separable :
    letI := (inclusion hm hn h).toAlgebra
    FiniteDimensional Km Kn ∧ Algebra.IsSeparable Km Kn := by
  let := (inclusion hm hn h).toAlgebra
  let : IsScalarTower (RatFunc ℚ) Km Kn :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ (rational_compat hm hn h x).symm)
  let : Module.Finite Km Kn := Module.Finite.of_restrictScalars_finite (RatFunc ℚ) Km Kn
  let : CharZero Km := charZero_of_injective_ringHom (f := GlobalTate.rationalBase ℚ M hm)
    (GlobalTate.rationalBase ℚ M hm).injective
  exact ⟨inferInstance,inferInstance⟩

private theorem finite_integral_of_algHom {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Finite R B] (f : A →ₐ[R] B) :
    letI : Algebra A B := f.toRingHom.toAlgebra
    f.toRingHom.Finite ∧ Algebra.IsIntegral A B := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have comp_eq : f.toRingHom.comp (algebraMap R A) = algebraMap R B :=
    RingHom.ext f.commutes
  have finite : f.toRingHom.Finite := RingHom.Finite.of_comp_finite
    (f := algebraMap R A) (g := f.toRingHom)
    (comp_eq.symm ▸ RingHom.finite_algebraMap.mpr inferInstance)
  let _ : Module.Finite A B := finite
  exact ⟨finite, inferInstance⟩

theorem finite_integral :
    letI : Algebra Rm Rn := (affineInclusion hm hn h).toRingHom.toAlgebra
    (affineInclusion hm hn h).toRingHom.Finite ∧ Algebra.IsIntegral Rm Rn :=
  finite_integral_of_algHom (R := ℚ[X]) (affineInclusion hm hn h)

/-- The two inclusions send a regular function to the same fraction. -/
theorem affine_square :
    (inclusion hm hn h).comp (algebraMap Rm Km) =
      (algebraMap Rn Kn).comp (affineInclusion hm hn h).toRingHom :=
  RingHom.ext fun _ ↦ rfl

end OggCES.J0.Forgetful
