/-
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Periodicity of the extension from the upper half-plane

Translation by a real number preserves each half-plane. On the closed
lower half-plane the standard extension through `ofComplex` is constant.
-/

namespace OggCES.Compat

open Function UpperHalfPlane

/-- A real translation period on the upper half-plane is a period of
the extension through `UpperHalfPlane.ofComplex`. -/
theorem periodic_comp_ofComplex {f : ℍ → ℂ} {h : ℝ}
    (period : ∀ z : ℍ, f (h +ᵥ z) = f z) : Periodic (f ∘ ofComplex) h := by
  intro z
  by_cases hz : 0 < z.im
  · have hp : 0 < (z + h).im := by simpa using hz
    simp only [comp_apply, ofComplex_apply_of_im_pos hp, ofComplex_apply_of_im_pos hz]
    convert period ⟨z, hz⟩ using 2
    ext
    simp [add_comm]
  · have hp : (z + h).im ≤ 0 := by simpa using not_lt.mp hz
    simp [comp_apply, ofComplex_apply_of_im_nonpos hp, ofComplex_apply_of_im_nonpos (not_lt.mp hz)]

end OggCES.Compat
