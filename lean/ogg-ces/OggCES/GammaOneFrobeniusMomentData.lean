import Theorems.Thm_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
import Theorems.Thm_AlgebraicCurve_constantsAreBase_of_apply_algebraMap_eq_pow_card
import Theorems.Thm_AlgebraicCurve_Pic0_exists_monic_natCard_fixedPoints_iterate_eq_resultant_of_pushforwardAlong_frobenius
import Mathlib.Dynamics.FixedPoints.Basic

/-! # Frobenius power sums and the order of the finite-field Fourier Jacobian -/

noncomputable section
namespace OggCES.J1.GoodReduction
open AlgebraicCurve ModularCurve
open scoped MatrixGroups
open P2MW.S_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.ModularCurve.QExpWeilTorsion
  (cst baseChange FF exists_transcendental_generator exists_finset_adjoin_eq_top adjoin_range_baseChange_eq_top frobenius_baseChange)

private theorem fixed_card_le_of_dvd {X : Type*} (f : X → X) {i j : ℕ} (d : i ∣ j)
    (finite : (Function.fixedPoints f^[j]).Finite) :
    Nat.card (Function.fixedPoints f^[i]) ≤ Nat.card (Function.fixedPoints f^[j]) := by
  let := finite.to_subtype
  apply Nat.card_le_card_of_injective (Set.inclusion ?_) (Set.inclusion_injective _)
  intro x hx
  obtain ⟨k, rfl⟩ := d
  rw [Function.iterate_mul]
  exact (show Function.IsFixedPt f^[i] x from hx).iterate k

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 350000 in
/-- One multiset of roots controls both the fixed Picard group and the point
counts over every finite extension. In particular the power-sum differences
are bounded whenever one extension degree divides the other. -/
theorem fixed_weil_root_data (K : Type*) [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (halg : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ p ^ n = a) (Γ : Subgroup SL(2, ℤ))
    (hF : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ))) (qExpFunctionFieldC K Γ)) :
    let T := qExpFrobeniusPushforwardModL K Γ p
    (Function.fixedPoints (⇑T)).Finite ∧ ∃ s : Multiset ℂ,
      s.card = 2*genusFF K (qExpFunctionFieldC K Γ) ∧ (∀ z ∈ s, ‖z‖ = Real.sqrt p) ∧
      (Nat.card (Function.fixedPoints (⇑T)) : ℝ) = ‖(s.map (fun z => 1-z)).prod‖ ∧
      ∀ i j : ℕ, 0 < i → 0 < j → i ∣ j →
        ((s.map (fun z => z^j)).sum).re - ((s.map (fun z => z^i)).sum).re ≤ (p : ℝ)^j-(p : ℝ)^i := by
  classical
  obtain ⟨x, hx, fd⟩ := id hF
  have := fd
  have := AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField hx fd
  let : Algebra (FF (ZMod p) Γ) (FF K Γ) := (baseChange (cst K p) Γ).toAlgebra
  obtain ⟨x₀, hx₀, hxK⟩ := exists_transcendental_generator (cst K p) Γ ⟨x, hx⟩
  have : FiniteDimensional (IntermediateField.adjoin K ({baseChange (cst K p) Γ x₀} : Set (FF K Γ))) (FF K Γ) :=
    AlgebraicCurve.finiteDimensional_adjoin_of_transcendental x hxK
  have fd₀ := (finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap (cst K p) Γ x₀
    (baseChange (cst K p) Γ x₀) hx₀ rfl).1
  have tr : Transcendental (ZMod p) x₀ := fun h => hx₀ (IntermediateField.isAlgebraic_iff.mp h)
  have := AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField tr fd₀
  have fg := exists_finset_adjoin_eq_top (k := ZMod p) x₀
  have gen := adjoin_range_baseChange_eq_top (cst K p) Γ
  let φ := qExpFrobeniusModL K Γ p
  let int := qExpFrobeniusModL_isIntegral K Γ p
  let T := qExpFrobeniusPushforwardModL K Γ p
  have action (y : FF (ZMod p) Γ) : φ (algebraMap _ (FF K Γ) y) = algebraMap _ (FF K Γ) (y ^ Nat.card (ZMod p)) := by
    rw [Nat.card_zmod]
    exact frobenius_baseChange K Γ p y
  have constants := constantsAreBase_of_apply_algebraMap_eq_pow_card (ZMod p) K _ _ fg gen φ action
  have periods : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ Nat.card (ZMod p) ^ n = a := by simpa only [Nat.card_zmod] using halg
  obtain ⟨⟨pd, fin, fi, norm⟩, _⟩ := qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental K Γ hF
  have := pd
  have push (D : Divisor.degZero (K := K) (F := FF K Γ)) :
      T (Pic0.mk D) = Pic0.mk ⟨Divisor.pushforwardAlong φ int D, Divisor.pushforwardAlong_mem_degZero φ int D.2⟩ := by
    dsimp only [T]
    rw [qExpFrobeniusPushforwardModL_mk fin fi norm]
    rfl
  obtain ⟨P, monic, deg, coeff, pts, classes⟩ :=
    Pic0.exists_monic_natCard_fixedPoints_iterate_eq_resultant_of_pushforwardAlong_frobenius
      (ZMod p) K (FF (ZMod p) Γ) (FF K Γ) fg constants gen periods φ int action T push
  have roots := norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq
    (ZMod p) K _ _ fg gen φ int action P monic deg coeff (fun n hn => (pts n hn).2)
  rw [Nat.card_zmod] at roots
  let s := (P.map (Int.castRingHom ℂ)).roots
  have count : s.card = 2*genusFF K (FF K Γ) :=
    (IsAlgClosed.splits (P.map (Int.castRingHom ℂ))).natDegree_eq_card_roots.symm.trans ((monic.natDegree_map _).trans deg)
  obtain ⟨finite, eq, _⟩ := classes 1 one_pos
  simp only [Function.iterate_one, pow_one] at finite eq
  refine ⟨finite, s, count, roots, ?_, fun i j ip jp dij => ?_⟩
  · simpa only [Complex.norm_natCast] using congrArg (fun u : ℂ => ‖u‖) eq
  · let f := Place.restrictAlong φ int
    have le : (Nat.card (Function.fixedPoints f^[i]) : ℝ) ≤ (Nat.card (Function.fixedPoints f^[j]) : ℝ) := by
      exact_mod_cast fixed_card_le_of_dvd f dij (pts j jp).1
    have form (n : ℕ) (pos : 0 < n) : (Nat.card (Function.fixedPoints f^[n]) : ℝ) =
        (p : ℝ)^n+1-((s.map (fun z => z^n)).sum).re := by
      have line := congrArg Complex.re (pts n pos).2
      simpa only [s, f, Nat.card_zmod, Complex.natCast_re, Complex.sub_re, Complex.add_re, Complex.one_re,
        ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re] using line
    linarith only [le, form i ip, form j jp]

end OggCES.J1.GoodReduction
