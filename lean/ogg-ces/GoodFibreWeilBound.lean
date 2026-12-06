/-
SPDX-License-Identifier: Apache-2.0
Adapted from the FLT dependency pinned in lakefile.toml; see LICENSE and NOTICE.

The coefficient embedding, finite generators, and Frobenius pushforward comparison
are adapted from S_ModularCurve_finite_fixedPoints_frobeniusPushforwardModL_comp_self
at the FLT revision pinned in lakefile.toml.
-/
import GoodPrimeTorsionBound
import Theorems.Thm_AlgebraicCurve_constantsAreBase_of_apply_algebraMap_eq_pow_card
import Theorems.Thm_AlgebraicCurve_Pic0_exists_monic_natCard_fixedPoints_iterate_eq_resultant_of_pushforwardAlong_frobenius
import Theorems.Thm_AlgebraicCurve_norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq
import Theorems.Thm_ModularCurve_frobeniusInputsModL
import Theorems.Thm_ModularCurve_genusFF_modularFunctionFieldFullC_eq_genusFF_modularFunctionFieldBar
import Theorems.Thm_ModularCurve_isCurveOver_modularFunctionFieldFullC

/-!
# The Weil bound for the good fibres of the modular Jacobian

The Frobenius point-count formula bounds the size of its fixed subgroup by
`(1 + √p) ^ (2 * genus)`. Good reduction then gives a numerical bound on every
odd-primary subgroup of the rational modular Jacobian.
-/

noncomputable section

namespace ModularCurve.Cuspidal

open AlgebraicCurve IsLocalRing

private theorem coeffMap_mem (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] (N : ℕ) [NeZero N]
    {x : LaurentSeries (ZMod ℓ)} (hx : x ∈ modularFunctionFieldFullC (ZMod ℓ) N) :
    coeffMap (ZMod.castHom (dvd_refl ℓ) K) x ∈ modularFunctionFieldFullC K N := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨d, hne, hdvd, rfl⟩ := hy
    have := hne
    rw [coeffMap_qExpand, coeffMap_jqModC]
    exact jqModCd_mem_full K N hdvd
  | algebraMap a =>
    rw [algebraMap_laurentSeries_eq_single, coeffMap_single, ← algebraMap_laurentSeries_eq_single]
    exact IntermediateField.algebraMap_mem _ _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | inv y _ hy =>
    rw [map_inv₀]
    exact inv_mem hy
  | mul y z _ _ hy hz =>
    rw [map_mul]
    exact mul_mem hy hz

private def formEmb (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] (N : ℕ)
    [NeZero N] : modularFunctionFieldFullC (ZMod ℓ) N →+* modularFunctionFieldFullC K N where
  toFun x := ⟨coeffMap (ZMod.castHom (dvd_refl ℓ) K) x, coeffMap_mem K ℓ N x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private theorem coe_formEmb (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] (N : ℕ)
    [NeZero N] (x : modularFunctionFieldFullC (ZMod ℓ) N) :
    (formEmb K ℓ N x : LaurentSeries K) = coeffMap (ZMod.castHom (dvd_refl ℓ) K) x := rfl

private theorem divisorExpansionsC_finite (R : Type*) [Field R] (N : ℕ) [NeZero N] :
    (divisorExpansionsC R N).Finite := by
  classical
  let g : ℕ → LaurentSeries R := fun d =>
    if h : d = 0 then 0 else by have : NeZero d := ⟨h⟩; exact qExpand R d (jqModC R)
  refine ((Finset.range (N + 1)).finite_toSet.image g).subset ?_
  rintro x ⟨d, hne, hdvd, rfl⟩
  refine ⟨d, ?_, ?_⟩
  · exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hdvd)))
  · simp only [g, dif_neg hne.ne]

private theorem mem_of_forall_mem (R : Type*) [Field R] (N : ℕ) [NeZero N]
    (E : IntermediateField R (modularFunctionFieldFullC R N))
    (hE : ∀ (x : modularFunctionFieldFullC R N), (x : LaurentSeries R) ∈ divisorExpansionsC R N → x ∈ E)
    (v : LaurentSeries R) (hv : v ∈ modularFunctionFieldFullC R N) :
    (⟨v, hv⟩ : modularFunctionFieldFullC R N) ∈ E := by
  induction hv using IntermediateField.adjoin_induction with
  | mem y hy => exact hE _ hy
  | algebraMap a => exact E.algebraMap_mem a
  | add y z hy0 hz0 hy hz =>
    have e : (⟨y + z, add_mem hy0 hz0⟩ : modularFunctionFieldFullC R N) = ⟨y, hy0⟩ + ⟨z, hz0⟩ :=
      Subtype.ext (IntermediateField.coe_add (modularFunctionFieldFullC R N) ⟨y, hy0⟩ ⟨z, hz0⟩).symm
    rw [e]
    exact add_mem hy hz
  | inv y hy0 ih =>
    have e : (⟨y⁻¹, inv_mem hy0⟩ : modularFunctionFieldFullC R N) = ⟨y, hy0⟩⁻¹ :=
      Subtype.ext (IntermediateField.coe_inv (modularFunctionFieldFullC R N) ⟨y, hy0⟩).symm
    rw [e]
    exact inv_mem ih
  | mul y z hy0 hz0 hy hz =>
    have e : (⟨y * z, mul_mem hy0 hz0⟩ : modularFunctionFieldFullC R N) = ⟨y, hy0⟩ * ⟨z, hz0⟩ :=
      Subtype.ext (IntermediateField.coe_mul (modularFunctionFieldFullC R N) ⟨y, hy0⟩ ⟨z, hz0⟩).symm
    rw [e]
    exact mul_mem hy hz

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

/-- The order of the Frobenius-fixed subgroup of the modular Jacobian in
characteristic p is at most the Weil bound for its genus. -/
theorem goodFibreFixed_card_le (K : Type*) [Field K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (halg : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ p ^ n = a) (N : ℕ) [NeZero N] :
    (Nat.card (goodFibreFixed N K p) : ℝ) ≤
      (1 + Real.sqrt p) ^ (2 * genusFF K (modularFunctionFieldFullC K N)) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := isCurveOver_modularFunctionFieldFullC (ZMod p) N
  have := isCurveOver_modularFunctionFieldFullC K N
  let : Algebra (modularFunctionFieldFullC (ZMod p) N) (modularFunctionFieldFullC K N) :=
    (formEmb K p N).toAlgebra
  have halgebraMap : ∀ x : modularFunctionFieldFullC (ZMod p) N,
      algebraMap (modularFunctionFieldFullC (ZMod p) N) (modularFunctionFieldFullC K N) x =
        formEmb K p N x := fun _ => rfl

  have hfg : ∃ s : Finset (modularFunctionFieldFullC (ZMod p) N),
      IntermediateField.adjoin (ZMod p) (s : Set (modularFunctionFieldFullC (ZMod p) N)) = ⊤ := by
    refine ⟨((divisorExpansionsC_finite (ZMod p) N).preimage
      Subtype.val_injective.injOn).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    rintro ⟨v, hv⟩ -
    exact mem_of_forall_mem (ZMod p) N _
      (fun x hx => IntermediateField.subset_adjoin (ZMod p) _ hx) v hv
  have hgen : IntermediateField.adjoin K (Set.range (algebraMap (modularFunctionFieldFullC (ZMod p) N)
      (modularFunctionFieldFullC K N))) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, hv⟩ -
    refine mem_of_forall_mem K N _ (fun x hx => ?_) v hv
    obtain ⟨d, hne, hdvd, hx⟩ := hx
    have := hne
    refine IntermediateField.subset_adjoin K _
      ⟨⟨qExpand (ZMod p) d (jqModC (ZMod p)), jqModCd_mem_full (ZMod p) N hdvd⟩, Subtype.ext ?_⟩
    rw [halgebraMap, coe_formEmb, coeffMap_qExpand, coeffMap_jqModC]
    exact hx.symm

  have hφ : ∀ x : modularFunctionFieldFullC (ZMod p) N,
      frobeniusModL K N p (algebraMap _ (modularFunctionFieldFullC K N) x) =
        algebraMap _ (modularFunctionFieldFullC K N) (x ^ Nat.card (ZMod p)) := by
    intro x
    apply Subtype.ext
    rw [Nat.card_zmod, halgebraMap, halgebraMap, coe_frobeniusModL,
      coe_formEmb, coe_formEmb,
      SubmonoidClass.coe_pow, pow_char_eq_coeffMap_frobenius_qExpand, ZMod.frobenius_zmod,
      coeffMap_id, coeffMap_qExpand]
  have hC := constantsAreBase_of_apply_algebraMap_eq_pow_card (ZMod p) K
    (modularFunctionFieldFullC (ZMod p) N) (modularFunctionFieldFullC K N) hfg hgen
    (frobeniusModL K N p) hφ
  have halg' : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ Nat.card (ZMod p) ^ n = a := by
    intro a
    rw [Nat.card_zmod]
    exact halg a

  have hinputs := frobeniusInputsModL K N (ℓ := p)
  obtain ⟨hP, hfin, hFI, hN⟩ := hinputs
  have := hP
  have hT : ∀ D : Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N),
      frobeniusPushforwardModL K N p (Pic0.mk D) =
        Pic0.mk ⟨Divisor.pushforwardAlong (frobeniusModL K N p) (frobeniusModL_isIntegral K N p) D,
          Divisor.pushforwardAlong_mem_degZero (frobeniusModL K N p)
            (frobeniusModL_isIntegral K N p) D.2⟩ := by
    intro D
    rw [frobeniusPushforwardModL_mk hfin hFI hN]
    rfl
  have hmain :=
    Pic0.exists_monic_natCard_fixedPoints_iterate_eq_resultant_of_pushforwardAlong_frobenius
      (ZMod p) K (modularFunctionFieldFullC (ZMod p) N) (modularFunctionFieldFullC K N) hfg hC hgen
      halg' (frobeniusModL K N p) (frobeniusModL_isIntegral K N p) hφ (frobeniusPushforwardModL K N p)
      hT
  obtain ⟨P, monic, deg, coeff, points, classes⟩ := hmain
  have roots := norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq
    (ZMod p) K _ _ hfg hgen (frobeniusModL K N p) (frobeniusModL_isIntegral K N p)
    hφ P monic deg coeff (fun n hn => (points n hn).2)
  rw [Nat.card_zmod] at roots
  let F := frobeniusPushforwardModL K N p
  have same : (goodFibreFixed N K p : Set _) = Function.fixedPoints (⇑F) := by
    ext z
    change F z - z = 0 ↔ F z = z
    exact sub_eq_zero
  have card_eq := Nat.card_congr (Equiv.setCongr same)
  have point := (classes 1 one_pos).2.1
  simp only [Function.iterate_one, pow_one] at point
  change Nat.card (goodFibreFixed N K p) = Nat.card (Function.fixedPoints (⇑F)) at card_eq
  rw [card_eq]
  have abs_eq := congrArg norm point
  rw [Complex.norm_natCast] at abs_eq
  calc
    _ = _ := abs_eq
    _ ≤ (1 + Real.sqrt p) ^ (P.map (Int.castRingHom ℂ)).roots.card :=
      norm_prod_one_sub_le _ _ (Real.sqrt_nonneg _)
        (fun z hz => (roots z hz).le)
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg (p : ℝ)])
      exact ((P.map (Int.castRingHom ℂ)).card_roots'.trans Polynomial.natDegree_map_le).trans deg.le

/-- Good reduction bounds the cardinality of every odd-primary rational
torsion subgroup using the geometric genus in characteristic zero. -/
theorem rational_primary_card_le_weil (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime]
    (good : ¬ p ∣ N) (ℓ : ℕ) (prime : ℓ.Prime) (odd : 2 < ℓ) :
    Finite (AddCommGroup.primaryComponent (rationalPoints N) ℓ) ∧
      (Nat.card (AddCommGroup.primaryComponent (rationalPoints N) ℓ) : ℝ) ≤
        (1 + Real.sqrt p) ^ (2 * genusFF (AlgebraicClosure ℚ) (modularFunctionFieldBar N)) := by
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨p, Fact.out⟩
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def (Fact.out : p.Prime) hA
  let := ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat A
  have hQ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : @Algebra.IsAlgebraic ℤ (AlgebraicClosure ℚ) _ _ (Ring.toIntAlgebra _) :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := AlgebraicClosure ℚ)).mpr hQ
  obtain ⟨fin, each⟩ := primary_card_dvd_goodFibre N p good A hA σ hσ
  obtain ⟨finitePrimary, divisor⟩ := each ℓ prime odd
  have small := Nat.le_of_dvd (Nat.card_pos (α := goodFibreFixed N (ResidueField A) p)) divisor
  have hN : (N : ResidueField A) ≠ 0 := fun e => good ((CharP.cast_eq_zero_iff _ p _).mp e)
  have upper := goodFibreFixed_card_le (ResidueField A)
    (fun a => ValuationSubring.exists_pow_prime_pow_eq_self_of_isAlgebraic A p a) N
  rw [genusFF_modularFunctionFieldFullC_eq_genusFF_modularFunctionFieldBar _ N hN] at upper
  exact ⟨finitePrimary, (by exact_mod_cast small : (_ : ℝ) ≤ _).trans upper⟩

#print axioms goodFibreFixed_card_le
#print axioms rational_primary_card_le_weil

end ModularCurve.Cuspidal
