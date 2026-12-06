module

public import OggCES.JLineFunctions
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.Analysis.Analytic.Order

/-! The actual local ramification indices of j on the upper half-plane. -/
@[expose] public section
noncomputable section
namespace OggCES.J0
open UpperHalfPlane ModularForm EisensteinSeries Derivative Filter
open scoped Topology Manifold

private abbrev E4c := (E₄ : ℍ → ℂ) ∘ ofComplex
private abbrev E6c := (E₆ : ℍ → ℂ) ∘ ofComplex
private abbrev Dc := discriminant ∘ ofComplex
private abbrev Jc := analyticJ ∘ ofComplex
private abbrev period := 2 * (Real.pi : ℂ) * Complex.I

private theorem period_ne : period ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private theorem hol_of_upper {F : ℍ → ℂ} (hf : MDiff F) (z : ℍ) :
    AnalyticAt ℂ (F ∘ ofComplex) (z:ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

private theorem ramanujan_derivatives (z : ℍ) :
    deriv E4c z = period*((E2 z*E₄ z - E₆ z)/3) ∧
    deriv E6c z = period*((E2 z*E₆ z - E₄ z^2)/2) ∧
    deriv Dc z = period*(E2 z*discriminant z) := by
  have a := congrFun normalizedDerivOfComplex_E₄ z
  have b := congrFun normalizedDerivOfComplex_E₆ z
  have c := congrFun normalizedDerivOfComplex_discriminant z
  change period⁻¹ * deriv E4c z = (3:ℂ)⁻¹ * (E2 z * E₄ z - E₆ z) at a
  change period⁻¹ * deriv E6c z = (2:ℂ)⁻¹ * (E2 z * E₆ z - E₄ z^2) at b
  change period⁻¹ * deriv Dc z = E2 z * discriminant z at c
  rw [inv_mul_eq_iff_eq_mul₀ period_ne] at a b c
  exact ⟨by rw [a]; ring,by rw [b]; ring,c⟩

theorem deriv_analyticJ (z : ℍ) :
    deriv (analyticJ ∘ ofComplex) z = -(2 * (Real.pi : ℂ) * Complex.I) * E₄ z ^ 2 * E₆ z / discriminant z := by
  have a : AnalyticAt ℂ E4c (z:ℂ) := hol_of_upper (ModularFormClass.holo E₄) z
  have d : AnalyticAt ℂ Dc (z:ℂ) := hol_of_upper (CuspFormClass.holo CuspForm.discriminant) z
  have dn : Dc z ≠ 0 := by simpa [Dc] using discriminant_ne_zero z
  have eval4 : E4c z = E₄ z := by simp [E4c]
  have evalD : Dc z = discriminant z := by simp [Dc]
  change deriv (E4c^3 / Dc) (z:ℂ) = -period * E₄ z^2 * E₆ z / discriminant z
  rw [deriv_div (a.pow 3).differentiableAt d.differentiableAt dn,deriv_pow a.differentiableAt,
    (ramanujan_derivatives z).1,(ramanujan_derivatives z).2.2,Pi.pow_apply,eval4,evalD]
  field_simp [discriminant_ne_zero z]
  ring

theorem j_sub_1728 (z : ℍ) : analyticJ z - 1728 = E₆ z^2 / discriminant z := by
  have hd := discriminant_eq_E₄_cube_sub_E₆_sq z
  rw [analyticJ]
  field_simp [discriminant_ne_zero z]
  linear_combination -1728 * hd

theorem analyticJ_local_multiplicity (z : ℍ) :
    analyticOrderNatAt (fun w : ℂ ↦ analyticJ (ofComplex w) - analyticJ z) (z:ℂ) =
      if analyticJ z = 0 then 3 else if analyticJ z = 1728 then 2 else 1 := by
  classical
  have a : AnalyticAt ℂ E4c (z:ℂ) := hol_of_upper (ModularFormClass.holo E₄) z
  have b : AnalyticAt ℂ E6c (z:ℂ) := hol_of_upper (ModularFormClass.holo E₆) z
  have d : AnalyticAt ℂ Dc (z:ℂ) := hol_of_upper (CuspFormClass.holo CuspForm.discriminant) z
  have dn : Dc z ≠ 0 := by simpa [Dc] using discriminant_ne_zero z
  have invD := d.inv dn
  have ordD : analyticOrderAt Dc⁻¹ (z:ℂ) = 0 := invD.analyticOrderAt_eq_zero.mpr (inv_ne_zero dn)
  have eq4 : analyticJ z = 0 ↔ E₄ z = 0 := by simp [analyticJ,div_eq_zero_iff,discriminant_ne_zero]
  have eq6 : analyticJ z = 1728 ↔ E₆ z = 0 := by
    rw [← sub_eq_zero,j_sub_1728]; simp [div_eq_zero_iff,discriminant_ne_zero]
  split_ifs with zero special
  · have e4 := eq4.mp zero
    have e6 : E₆ z ≠ 0 := fun h ↦ (by norm_num : (0:ℂ) ≠ 1728) (zero.symm.trans (eq6.mpr h))
    have simple : analyticOrderAt E4c (z:ℂ) = 1 :=
      a.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simpa [E4c] using e4)
        (by rw [(ramanujan_derivatives z).1]; simp [e4,e6])
    have e : (fun w : ℂ ↦ analyticJ (ofComplex w) - analyticJ z) = E4c^3 * Dc⁻¹ := by
      funext w; rw [zero,sub_zero]; exact div_eq_mul_inv _ _
    rw [e,analyticOrderNatAt,analyticOrderAt_mul (a.pow 3) invD,analyticOrderAt_pow a,simple,ordD]
    norm_num
  · have e6 := eq6.mp special
    have e4 : E₄ z ≠ 0 := fun h ↦ zero (eq4.mpr h)
    have simple : analyticOrderAt E6c (z:ℂ) = 1 :=
      b.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simpa [E6c] using e6)
        (by rw [(ramanujan_derivatives z).2.1]; simp [e6,e4])
    have e : (fun w : ℂ ↦ analyticJ (ofComplex w) - analyticJ z) = E6c^2 * Dc⁻¹ := by
      funext w; simpa [special,E6c,Dc,div_eq_mul_inv] using j_sub_1728 (ofComplex w)
    rw [e,analyticOrderNatAt,analyticOrderAt_mul (b.pow 2) invD,analyticOrderAt_pow b,simple,ordD]
    norm_num
  · have dj : deriv Jc (z:ℂ) ≠ 0 := by
      rw [deriv_analyticJ]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr period_ne) (pow_ne_zero _ (eq4.not.mp zero)))
        (eq6.not.mp special)) (discriminant_ne_zero z)
    have o := (hol_of_upper analyticJ_holomorphic z).analyticOrderAt_sub_eq_one_of_deriv_ne_zero dj
    have v : Jc z = analyticJ z := by simp [Jc]
    change analyticOrderNatAt (fun w : ℂ ↦ Jc w - analyticJ z) _ = _
    rw [← v,analyticOrderNatAt,o]; rfl

end OggCES.J0

