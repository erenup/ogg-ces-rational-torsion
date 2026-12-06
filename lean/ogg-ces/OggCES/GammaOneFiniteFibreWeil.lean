/-
SPDX-License-Identifier: Apache-2.0
The Frobenius model over the residue field of ℚ at p follows the proof of
ModularCurve.finite_fixedPoints_iterate_qExpFrobeniusPushforwardModL at the
FLT revision pinned in lakefile.toml.
-/
import Theorems.Thm_ModularCurve_finite_fixedPoints_iterate_qExpFrobeniusPushforwardModL
import Theorems.Thm_ModularCurve_qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental
import Theorems.Thm_AlgebraicCurve_norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq

/-! # The Weil bound for Frobenius-fixed divisor classes on a Fourier curve -/

noncomputable section
namespace OggCES.J1.GoodReduction

open AlgebraicCurve ModularCurve
open P2MW.S_ModularCurve_finite_fixedPoints_iterate_qExpFrobeniusPushforwardModL
open scoped MatrixGroups

private theorem norm_prod_one_sub_le (s : Multiset ℂ) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ z ∈ s, ‖z‖ ≤ R) :
    ‖(s.map (fun z => 1 - z)).prod‖ ≤ (1 + R) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    have ha : ‖1 - a‖ ≤ 1 + R := by
      calc
        _ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_one]; linarith [h a (Multiset.mem_cons_self _ _)]
    exact mul_le_mul ha (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)))
      (norm_nonneg _) (by linarith)



set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Finiteness and the genus bound for the fixed Picard classes, using the
Frobenius of the finite-field model of the Fourier function field. -/
theorem fixed_card_le_weil (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p]
    (halg : ∀ a : κ, ∃ n : ℕ, 0 < n ∧ a^p^n = a)
    (Γ : Subgroup SL(2,ℤ)) [Γ.FiniteIndex] (transl : ModularGroup.T ∈ Γ)
    (Frob : QExpFrobeniusInputsModL κ Γ p) :
    let F := qExpFrobeniusPushforwardModL κ Γ p
    (Function.fixedPoints (⇑F)).Finite ∧
      (Nat.card (Function.fixedPoints (⇑F)) : ℝ) ≤ (1+Real.sqrt p)^(2*genusFF κ (qExpFunctionFieldC κ Γ)) := by
  classical
  let k := IsLocalRing.ResidueField ↥(FixFrobPen12.Zp p)
  let : CharP k p := FixFrobPen12.charP_residueField p
  let : Finite k := FixFrobPen12.finite_residueField p
  let : PerfectField k := FixFrobPen12.perfectField_residueField p
  let F₀ := qExpFunctionFieldC k Γ
  let : Algebra k F₀ := inferInstanceAs (Algebra k ↥(qExpFunctionFieldC k Γ))
  let F := qExpFrobeniusPushforwardModL κ Γ p
  obtain ⟨hP,hfin,hFI,hN⟩ := Frob
  have := hP
  obtain ⟨hcurve₀, hfg⟩ :=
    isCurveOver_and_exists_finset_adjoin_eq_top_qExpFunctionFieldC_residueField ℚ (FixFrobPen12.Zp p) Γ transl
  have := hcurve₀
  have : IsCurveOver κ (qExpFunctionFieldC κ Γ) := isCurveOver_qExpFunctionFieldC_of_isAlgClosed κ Γ transl

  let ι₀ : k →+* κ :=
    (ZMod.castHom (dvd_refl p) κ).comp (RingEquiv.ofBijective (FixFrobPen12.ψ p) ⟨(FixFrobPen12.ψ p).injective, FixFrobPen12.ψ_surjective p⟩).symm.toRingHom
  let : Algebra k κ := ι₀.toAlgebra

  let emb : F₀ →+* (qExpFunctionFieldC κ Γ) :=
    ((coeffMap ι₀).comp (qExpFunctionFieldC k Γ).toSubfield.subtype).codRestrict (qExpFunctionFieldC κ Γ)
      (fun x => coeffMap_mem_qExpFunctionFieldC_of_mem ι₀ Γ x.2)
  let : Algebra F₀ (qExpFunctionFieldC κ Γ) := emb.toAlgebra
  have hι : ∀ x : F₀, ((algebraMap F₀ (qExpFunctionFieldC κ Γ) x : (qExpFunctionFieldC κ Γ)) : LaurentSeries κ) = coeffMap ι₀ (x : LaurentSeries k) :=
    fun x => rfl

  have himage : ⇑(qExpFunctionFieldC κ Γ).val '' Set.range (algebraMap F₀ (qExpFunctionFieldC κ Γ)) =
      ⇑(coeffMap (algebraMap k κ)) '' ((qExpFunctionFieldC k Γ) : Set (LaurentSeries k)) := by
    ext s
    constructor
    · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
      exact ⟨(x : LaurentSeries k), x.2, (hι x).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨algebraMap F₀ (qExpFunctionFieldC κ Γ) ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, hι ⟨t, ht⟩⟩
  have hgen : IntermediateField.adjoin κ (Set.range (algebraMap F₀ (qExpFunctionFieldC κ Γ))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    set S : Set (qExpFunctionFieldC κ Γ) := Set.range (algebraMap F₀ (qExpFunctionFieldC κ Γ)) with hSdef
    have h1 : IntermediateField.adjoin κ (⇑(qExpFunctionFieldC κ Γ).val '' S) ≤
        (IntermediateField.adjoin κ S).map (qExpFunctionFieldC κ Γ).val := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      show _ ∈ ((IntermediateField.map (qExpFunctionFieldC κ Γ).val (IntermediateField.adjoin κ S) :
        IntermediateField κ (LaurentSeries κ)) : Set (LaurentSeries κ))
      rw [IntermediateField.coe_map]
      exact ⟨x, IntermediateField.subset_adjoin κ S hx, rfl⟩
    have hy0 : (y : LaurentSeries κ) ∈ IntermediateField.adjoin κ (⇑(qExpFunctionFieldC κ Γ).val '' S) := by
      rw [himage, ← qExpFunctionFieldC_eq_adjoin_image_coeffMap_qExpFunctionFieldC k κ Γ]
      exact y.2
    have hy : (y : LaurentSeries κ) ∈ ((IntermediateField.map (qExpFunctionFieldC κ Γ).val (IntermediateField.adjoin κ S) :
        IntermediateField κ (LaurentSeries κ)) : Set (LaurentSeries κ)) := h1 hy0
    rw [IntermediateField.coe_map] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have : z = y := Subtype.ext hzy
    rw [← this]; exact hz

  set φ := qExpFrobeniusModL κ Γ p with hφdef
  have hφ : ∀ x : F₀, φ (algebraMap F₀ (qExpFunctionFieldC κ Γ) x) = algebraMap F₀ (qExpFunctionFieldC κ Γ) (x ^ Nat.card k) := by
    intro x
    apply Subtype.ext
    rw [FixFrobPen12.natCard_residueField, coe_qExpFrobeniusModL, hι, hι, FixFrobPen12.qExpand_coeffMap',
      SubmonoidClass.coe_pow]
    congr 1
    exact qExpand_eq_pow_of_coeff_fixed k p _ (fun k => FixFrobPen12.pow_card_eq p _)
  have hC := AlgebraicCurve.constantsAreBase_of_apply_algebraMap_eq_pow_card k κ F₀ (qExpFunctionFieldC κ Γ) hfg hgen φ hφ
  have halg' : ∀ a : κ, ∃ m : ℕ, 0 < m ∧ a ^ Nat.card k ^ m = a := by
    rw [FixFrobPen12.natCard_residueField]; exact halg

  have hT : ∀ D : Divisor.degZero (K := κ) (F := (qExpFunctionFieldC κ Γ)),
      F (Pic0.mk D) = Pic0.mk ⟨Divisor.pushforwardAlong φ (qExpFrobeniusModL_isIntegral κ Γ p) D,
        Divisor.pushforwardAlong_mem_degZero φ (qExpFrobeniusModL_isIntegral κ Γ p) D.2⟩ := by
    intro D
    rw [show F = qExpFrobeniusPushforwardModL κ Γ p from rfl, qExpFrobeniusPushforwardModL_mk hfin hFI hN]
    rfl

  obtain ⟨P, monic, deg, coeff, points, classes⟩ :=
    Pic0.exists_monic_natCard_fixedPoints_iterate_eq_resultant_of_pushforwardAlong_frobenius
      k κ F₀ (qExpFunctionFieldC κ Γ) hfg hC hgen halg' φ (qExpFrobeniusModL_isIntegral κ Γ p) hφ F hT
  have roots := norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq
    k κ F₀ (qExpFunctionFieldC κ Γ) hfg hgen φ (qExpFrobeniusModL_isIntegral κ Γ p) hφ
    P monic deg coeff (fun n hn ↦ (points n hn).2)
  rw [show Nat.card k = p from FixFrobPen12.natCard_residueField p] at roots
  obtain ⟨finite, count, _⟩ := classes 1 one_pos
  simp only [Function.iterate_one,pow_one] at finite count
  refine ⟨finite,?_⟩
  have abs_eq := congrArg norm count
  rw [Complex.norm_natCast] at abs_eq
  calc
    _ = _ := abs_eq
    _ ≤ (1+Real.sqrt p)^(P.map (Int.castRingHom ℂ)).roots.card :=
      norm_prod_one_sub_le _ _ (Real.sqrt_nonneg _) (fun z hz ↦ (roots z hz).le)
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg (p : ℝ)])
      exact ((P.map (Int.castRingHom ℂ)).card_roots'.trans Polynomial.natDegree_map_le).trans deg.le

end OggCES.J1.GoodReduction

