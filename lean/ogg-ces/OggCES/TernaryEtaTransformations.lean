import OggCES.AnalyticJ
import OggCES.ComplexCubicCharacters

/-! # The two analytic cubic multipliers

The eighth and fourth powers in the eta transformations remove the
square root in the inversion formula. The Fricke involution at three
then gives the lower-unipotent transformation of the eta quotient. -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open UpperHalfPlane ModularForm EisensteinSeries Function ModularGroup RationalTranslation
open scoped MatrixGroups

/-- The analytic cube root of j used in the cubic kernel lemma. -/
def gammaTwo (z : ℍ) : ℂ := E₄ z / (eta z)^8

/-- The eta quotient whose cube descends to level three. -/
def etaQuotient (z : ℍ) : ℂ := (eta z / eta (3*(z:ℂ)))^4

theorem gammaTwo_cube (z : ℍ) : gammaTwo z ^ 3 = analyticJ z := by
  simp only [gammaTwo, analyticJ, discriminant, div_pow, ← pow_mul]

private def phase24 : ℂ := Complex.exp (2*Real.pi*Complex.I/24)

private theorem phase24_ne : phase24 ≠ 0 := Complex.exp_ne_zero _

private theorem phase24_eighth : phase24^8 = phase 3 := by
  unfold phase24 phase Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem eta_shift (z : ℂ) : eta (z+1) = phase24 * eta z := by
  have periodic : Periodic.qParam 1 (z+1) = Periodic.qParam 1 z := by
    simp [Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have leading : Periodic.qParam 24 (z+1) = phase24 * Periodic.qParam 24 z := by
    unfold Periodic.qParam phase24
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [eta, eta_q, leading, periodic, mul_assoc]

private theorem eta_shift_three (z : ℂ) : eta (z+3) = phase24^3 * eta z := by
  rw [show z+3 = z+1+1+1 by ring, eta_shift, eta_shift, eta_shift]
  ring

private theorem eta_invert_four {w : ℂ} (hw : 0 < w.im) :
    eta (-1/w)^4 = -(w^2) * eta w^4 := by
  have eqn := eta_comp_eq_csqrt_I_inv hw
  change eta (-1/w) = (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt w * eta w) at eqn
  have fourth (z : ℂ) (nz : z ≠ 0) : Complex.sqrt z ^ 4 = z^2 := by
    rw [sqrt_eq_exp nz, ← Complex.exp_nat_mul]
    ring_nf
    rw [show Complex.log z * 2 = (2 : ℕ) * Complex.log z by ring, Complex.exp_nat_mul, Complex.exp_log nz]
  rw [eqn, mul_pow, mul_pow, inv_pow, fourth _ Complex.I_ne_zero,
    fourth _ (show w ≠ 0 from fun e ↦ by simp [e] at hw), Complex.I_sq]
  ring

private theorem e4_transform (g : SL(2, ℤ)) (z : ℍ) :
    E₄ (g • z) = ((g 1 0 : ℂ)*z + g 1 1)^(4:ℤ) * E₄ z := by
  apply (ModularForm.slash_action_eq'_iff _ _ _ _).mp
  exact congrFun (E₄.slash_action_eq' _ ⟨g,rfl⟩) z

private theorem translate_coe (z : ℍ) : ((T • z : ℍ) : ℂ) = z+1 := by
  rw [modular_T_smul, coe_vadd, Complex.ofReal_one, add_comm]

theorem gammaTwo_S (z : ℍ) : gammaTwo (S • z) = gammaTwo z := by
  have e4 : E₄ (S • z) = (z : ℂ)^4 * E₄ z := by simpa [S] using e4_transform S z
  have es : eta ((S • z : ℍ) : ℂ)^8 = (z : ℂ)^4 * (eta z)^8 := by
    have sz : ((S • z : ℍ) : ℂ) = -1/(z:ℂ) := by
      rw [modular_S_smul]
      change (-(z:ℂ))⁻¹ = -1/(z:ℂ)
      simp [div_eq_mul_inv]
    rw [sz, show (8:ℕ)=4*2 by decide, pow_mul, eta_invert_four z.im_pos]
    ring
  rw [gammaTwo, gammaTwo, es, e4, mul_div_mul_left _ _ (pow_ne_zero _ z.ne_zero)]

theorem gammaTwo_T (z : ℍ) : gammaTwo (T • z) = (phase 3)⁻¹ * gammaTwo z := by
  have e4 : E₄ (T • z) = E₄ z := by simpa [T] using e4_transform T z
  rw [gammaTwo, gammaTwo, e4, translate_coe, eta_shift, mul_pow, phase24_eighth]
  ring

theorem etaQuotient_T (z : ℍ) :
    etaQuotient (T • z) = (phase 3)⁻¹ * etaQuotient z := by
  have h3 : 0 < (3*(z:ℂ)).im := by simpa [Complex.mul_im] using z.im_pos
  rw [etaQuotient, etaQuotient, translate_coe, eta_shift, show 3*((z:ℂ)+1) = 3*z+3 by ring,
    eta_shift_three, ← phase24_eighth]
  field_simp [phase24_ne, eta_ne_zero h3]

/-- The level-three Fricke involution on the upper half-plane. -/
def frickeThree (z : ℍ) : ℍ :=
  S • (⟨3*(z:ℂ), by simpa [Complex.mul_im] using z.im_pos⟩ : ℍ)

private theorem fricke_coe (z : ℍ) : (frickeThree z : ℂ) = -1/(3*(z:ℂ)) := by
  unfold frickeThree
  rw [modular_S_smul]
  change (-(3*(z:ℂ)))⁻¹ = -1/(3*(z:ℂ))
  simp [div_eq_mul_inv]

/-- The Fricke involution exchanges the eta quotient and nine times its inverse. -/
theorem etaQuotient_fricke (z : ℍ) : etaQuotient (frickeThree z) = 9 / etaQuotient z := by
  have h3 : 0 < (3*(z:ℂ)).im := by simpa [Complex.mul_im] using z.im_pos
  rw [etaQuotient, etaQuotient, fricke_coe, show 3*(-1/(3*(z:ℂ))) = -1/z by ring, div_pow,
    eta_invert_four h3, eta_invert_four z.im_pos]
  field_simp [z.ne_zero, eta_ne_zero h3, eta_ne_zero z.im_pos]
  ring

private theorem lower_fricke (z : ℍ) :
    frickeThree (T⁻¹ • frickeThree z) = (lowerGenerator 3).val • z := by
  have negShift (w : ℍ) : ((T⁻¹ • w : ℍ) : ℂ) = w-1 := by
    simpa [zpow_neg_one, sub_eq_add_neg] using (coe_T_zpow_smul_eq (n := (-1:ℤ)) (z := w))
  apply UpperHalfPlane.ext
  have den : 3*(-1/(3*(z:ℂ))-1) = -(3*(z:ℂ)+1)/z := by
    field_simp [z.ne_zero]
    ring
  have cancel (a b : ℂ) : -1/(-a/b) = b/a := by simp [div_eq_mul_inv]
  rw [fricke_coe, negShift, fricke_coe, den, cancel, coe_specialLinearGroup_apply]
  norm_num [lowerGenerator, lowerUnipotent]

theorem etaQuotient_lower (z : ℍ) :
    etaQuotient ((lowerGenerator 3).val • z) = (phase 3)⁻¹ * etaQuotient z := by
  have w := etaQuotient_T (T⁻¹ • frickeThree z)
  rw [smul_inv_smul] at w
  have p : phase 3 ≠ 0 := (phase_primitive (r:=3) (by decide)).ne_zero (by decide)
  rw [← lower_fricke, etaQuotient_fricke]
  have shift : etaQuotient (T⁻¹ • frickeThree z) = phase 3 * etaQuotient (frickeThree z) := by
    rw [w, ← mul_assoc, mul_inv_cancel₀ p, one_mul]
  rw [shift, etaQuotient_fricke]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end OggCES.J0.CubicCharacter
