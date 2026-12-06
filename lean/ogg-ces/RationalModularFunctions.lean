/-
SPDX-License-Identifier: Apache-2.0
-/
import Definitions.Def_ModularCurve_ArithmeticGalois
import P2M.Sol.S_ModularCurve_exists_algEquiv_laurentBaseChange_coeffMap_eq_of_arithmeticGalois_comm
import Theorems.Thm_AlgebraicCurve_IsCurveOver_exists_separating_transcendental
import Theorems.Thm_AlgebraicCurve_Place_mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed
import Theorems.Thm_ModularCurve_essFiniteType_modularFunctionFieldBar
import Theorems.Thm_ModularCurve_isCurveOver_modularFunctionFieldBar
import Definitions.Def_AlgebraicCurve_ConstantReduction

/-!
# Rational functions defining invariant principal divisors

A nonzero Fourier coefficient normalizes a function with a prescribed divisor.
If the divisor is Galois invariant, every conjugate of the normalized generator
has both the same divisor and the same coefficient. This gives a generator in
the rational modular function field.
-/

noncomputable section

namespace ModularCurve

open AlgebraicCurve

local notation "Qbar" => AlgebraicClosure ℚ

/-- The coefficient embedding of a rational Fourier field into its geometric base change. -/
def rationalFunctionHom (F : IntermediateField ℚ (LaurentSeries ℚ)) :
    F →+* laurentBaseChange Qbar F :=
  ((coeffEmb Qbar).comp F.subtype).codRestrict _ fun x =>
    coeffEmb_mem_laurentBaseChange Qbar x.property

open P2MW.S_ModularCurve_exists_algEquiv_laurentBaseChange_coeffMap_eq_of_arithmeticGalois_comm in
/-- A geometric Fourier function is rational exactly when every coefficient
automorphism fixes it. -/
theorem mem_range_rationalFunctionHom_iff (F : IntermediateField ℚ (LaurentSeries ℚ))
    (x : laurentBaseChange Qbar F) :
    x ∈ Set.range (rationalFunctionHom F) ↔ ∀ σ : Gal(Qbar/ℚ), arithmeticGalois F σ • x = x := by
  constructor
  · rintro ⟨y, rfl⟩ σ
    apply Subtype.ext
    rw [coe_arithmeticGalois_smul]
    exact coeffMap_coeffEmb σ y.val
  · intro fixed
    obtain ⟨y, hy⟩ :=
      W0A.exists_eq_emb_of_forall_smul_eq
        F (algebraMap ℚ Qbar) x (fun σ _ => fixed σ)
    have rat (w : LaurentSeries ℚ) : coeffEmb ℚ w = w := by
      ext i
      simp only [coeffEmb_coeff, Algebra.algebraMap_self_apply]
    have inc : laurentBaseChange ℚ F ≤ F := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨w, hw, rfl⟩
      rwa [rat]
    exact ⟨⟨y.val, inc y.property⟩, hy⟩

variable (N : ℕ) [NeZero N]

local notation "Fbar" => modularFunctionFieldBar N

/-- Modular functions with the same orders at all geometric places differ by a constant. -/
theorem eq_const_mul_of_forall_ord_eq {f g : Fbar} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ∀ v : Place Qbar Fbar, v.ord f = v.ord g) :
    ∃ c : Qbar, c ≠ 0 ∧ f = algebraMap Qbar Fbar c * g := by
  let := isCurveOver_modularFunctionFieldBar N
  let := essFiniteType_modularFunctionFieldBar N
  obtain ⟨t, ht, hfinite, _⟩ := IsCurveOver.exists_separating_transcendental (K := Qbar) (F := Fbar)
  have hz (v : Place Qbar Fbar) : v.ord (f / g) = 0 := by
    rw [div_eq_mul_inv, v.ord_mul hf (inv_ne_zero hg), v.ord_inv, h v, add_neg_cancel]
  obtain ⟨c, hc⟩ := Place.mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed t ht hz
  refine ⟨c, ?_, (div_eq_iff hg).mp hc.symm⟩
  rintro rfl
  exact div_ne_zero hf hg (hc.symm.trans (map_zero _))

omit [NeZero N] in
private theorem coeff_const_mul (c : Qbar) (g : Fbar) (k : ℤ) :
    ((algebraMap Qbar Fbar c * g : Fbar) : LaurentSeries Qbar).coeff k =
      c * (g : LaurentSeries Qbar).coeff k := by
  change ((algebraMap Qbar (LaurentSeries Qbar) c) * (g : LaurentSeries Qbar)).coeff k = _
  rw [algebraMap_laurentSeries_eq_single, HahnSeries.single_zero_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

/-- Every Galois-invariant geometric principal divisor on the actual modular
curve has a generator in the rational function field of the same level. -/
theorem exists_rational_function_of_fixed_principal (C : Divisor Qbar Fbar)
    (principal : Divisor.IsPrincipal C)
    (fixed : ∀ σ : Gal(Qbar/ℚ), arithmeticGalois (modularFunctionFieldFull N) σ • C = C) :
    ∃ f : modularFunctionFieldFull N, f ≠ 0 ∧ ∀ v : Place Qbar Fbar,
      C v = v.ord (rationalFunctionHom (modularFunctionFieldFull N) f) := by
  obtain ⟨g, hg, hdiv⟩ := principal
  let k := (g : LaurentSeries Qbar).order
  let c := (g : LaurentSeries Qbar).coeff k
  have hc : c ≠ 0 := fun h => hg (Subtype.ext (HahnSeries.coeff_order_eq_zero.mp h))
  let u := algebraMap Qbar Fbar c⁻¹ * g
  have hu : u ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr (inv_ne_zero hc)) hg
  have hcoeff : (u : LaurentSeries Qbar).coeff k = 1 := by
    rw [show u = _ from rfl, coeff_const_mul]
    exact inv_mul_cancel₀ hc
  have hord (v : Place Qbar Fbar) : C v = v.ord u := by
    rw [hdiv, show u = _ from rfl, v.ord_mul ((map_ne_zero _).mpr (inv_ne_zero hc)) hg,
      ConstantReduction.ord_algebraMap v (inv_ne_zero hc), zero_add]
  have invariant (σ : Gal(Qbar/ℚ)) : arithmeticGalois (modularFunctionFieldFull N) σ • u = u := by
    let a := arithmeticGalois (modularFunctionFieldFull N) σ
    have hσ : a • u ≠ 0 := (map_ne_zero (SemilinearAut.toRingAut a)).mpr hu
    have same (v : Place Qbar Fbar) : v.ord (a • u) = v.ord u := by
      have hs := SemilinearAut.ord_smul a (a⁻¹ • v) u
      rw [smul_inv_smul] at hs
      rw [hs, ← hord, ← hord, ← SemilinearAut.divisor_smul_apply, fixed σ]
    obtain ⟨b, _, hb⟩ := eq_const_mul_of_forall_ord_eq N hσ hu same
    have e : 1 = b := calc
      1 = ((arithmeticGalois (modularFunctionFieldFull N) σ • u : Fbar) :
          LaurentSeries Qbar).coeff k := by
        rw [coe_arithmeticGalois_smul, coeffMap_coeff, hcoeff, map_one]
      _ = ((algebraMap Qbar Fbar b * u : Fbar) : LaurentSeries Qbar).coeff k :=
        congrArg (fun z : Fbar => (z : LaurentSeries Qbar).coeff k) hb
      _ = b := by rw [coeff_const_mul N b u k, hcoeff, mul_one]
    rw [← e, map_one, one_mul] at hb
    exact hb
  obtain ⟨f, hf⟩ := (mem_range_rationalFunctionHom_iff _ u).mpr invariant
  refine ⟨f, fun h => hu (hf.symm.trans (h ▸ map_zero _)), ?_⟩
  simpa only [hf] using hord

#print axioms mem_range_rationalFunctionHom_iff
#print axioms exists_rational_function_of_fixed_principal

end ModularCurve
