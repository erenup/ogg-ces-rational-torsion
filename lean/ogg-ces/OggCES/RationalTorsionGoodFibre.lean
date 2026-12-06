import GoodFibreWeilBound
import Theorems.Thm_ModularCurve_eq_zero_of_reductionModL_eq_zero_of_nsmul_eq_zero
import Mathlib.Data.Nat.Factorization.Induction

/-! # Simultaneous reduction of all rational torsion at an odd good prime -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
namespace ModularCurve.Cuspidal
open IsLocalRing AlgebraicCurve

/-- At any odd good prime p the entire rational torsion subgroup injects into
the Frobenius-fixed special fibre. At p-primary order the proof uses rationality;
for orders prime to p one uses geometric injectivity of reduction. -/
theorem rational_torsion_card_dvd_good_fibre (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime]
    (good : ¬ p ∣ N) (odd : 2 < p) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [CharP (ResidueField A) p] (σ : Gal(AlgebraicClosure ℚ/ℚ)) (hσ : A.IsFrobeniusAt σ p) :
    Finite (AddCommGroup.torsion (rationalPoints N)) ∧
      Nat.card (AddCommGroup.torsion (rationalPoints N)) ∣ Nat.card (goodFibreFixed N (ResidueField A) p) := by
  let inputs := reductionInputsModL_of_not_dvd N good A hA
  let J := rationalPoints N
  let T := AddCommGroup.torsion J
  let red := (reductionModL A N).comp (rationalPoints N).subtype
  have detect (n : ℕ) : 0 < n → ∀ x : J, n • x = 0 → red x = 0 → x = 0 := by
    induction n using Nat.recOnMul with
    | zero => simp
    | one =>
      intro _ x kill _
      simpa using kill
    | prime q hq =>
      intro _ x kill zero
      apply Subtype.ext
      have killed := congrArg (rationalPoints N).subtype kill
      change q • x.val = 0 at killed
      change reductionModL A N x.val = 0 at zero
      by_cases eqn : q = p
      · subst q
        apply jZero_reduction_injective_primary_fixed N p good A hA p Fact.out odd x.val 0
        · intro z hz τ
          rcases Set.mem_insert_iff.mp hz with hx | h0
          · exact hx ▸ x.property τ
          · rw [Set.mem_singleton_iff.mp h0]
            exact (0 : rationalPoints N).property τ
        · exact ⟨1,by simpa using killed⟩
        · exact ⟨0,by simp⟩
        · rw [map_zero]
          exact zero
      · exact eq_zero_of_reductionModL_eq_zero_of_nsmul_eq_zero N good A hA inputs q
          (fun dv ↦ eqn ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).mp dv).symm) x.val killed zero
    | mul a b ha hb =>
      intro pos x kill zero
      apply hb (Nat.pos_of_mul_pos_left pos) x _ zero
      exact ha (Nat.pos_of_mul_pos_right pos) (b • x) (by simpa only [smul_smul] using kill)
        (by rw [map_nsmul,zero,smul_zero])
  let spec : T →+ goodFibreFixed N (ResidueField A) p :=
    (red.comp T.subtype).codRestrict _ fun x ↦ by
      apply sub_eq_zero.mpr
      have e := reductionModL_smul_of_isFrobeniusAt N A inputs σ hσ x.val.val
      rw [x.val.property σ] at e
      exact e.symm
  have inj : Function.Injective spec := by
    intro x y eqn
    obtain ⟨n,pos,kill⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (x-y).property
    have rxy : red x.val = red y.val := congrArg Subtype.val eqn
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact detect n pos (x.val-y.val) kill (by rw [map_sub,rxy,sub_self])
  let _ := (primary_card_dvd_goodFibre N p good A hA σ hσ).1
  exact ⟨Finite.of_injective spec inj,AddSubgroup.card_dvd_of_injective spec inj⟩

/-- The whole rational torsion subgroup has cardinality at most the Weil bound
of any odd good fibre, with the genus evaluated on the characteristic-zero curve. -/
theorem rational_torsion_card_le_weil (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime]
    (good : ¬ p ∣ N) (odd : 2 < p) :
    Finite (AddCommGroup.torsion (rationalPoints N)) ∧
      (Nat.card (AddCommGroup.torsion (rationalPoints N)) : ℝ) ≤
        (1 + Real.sqrt p) ^ (2 * genusFF (AlgebraicClosure ℚ) (modularFunctionFieldBar N)) := by
  obtain ⟨A,σ,hA,hσ⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨p,Fact.out⟩
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def (Fact.out : p.Prime) hA
  let := ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat A
  have hQ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : @Algebra.IsAlgebraic ℤ (AlgebraicClosure ℚ) _ _ (Ring.toIntAlgebra _) :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := AlgebraicClosure ℚ)).mpr hQ
  obtain ⟨fin,dv⟩ := rational_torsion_card_dvd_good_fibre N p good odd A hA σ hσ
  let _ := (primary_card_dvd_goodFibre N p good A hA σ hσ).1
  have small := Nat.le_of_dvd (Nat.card_pos (α := goodFibreFixed N (ResidueField A) p)) dv
  have hN : (N : ResidueField A) ≠ 0 := fun e ↦ good ((CharP.cast_eq_zero_iff _ p _).mp e)
  have upper := goodFibreFixed_card_le (ResidueField A)
    (fun a ↦ ValuationSubring.exists_pow_prime_pow_eq_self_of_isAlgebraic A p a) N
  rw [genusFF_modularFunctionFieldFullC_eq_genusFF_modularFunctionFieldBar _ N hN] at upper
  exact ⟨fin,(by exact_mod_cast small : (_ : ℝ) ≤ _).trans upper⟩

end ModularCurve.Cuspidal
