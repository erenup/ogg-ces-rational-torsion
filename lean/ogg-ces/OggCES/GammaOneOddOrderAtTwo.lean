import OggCES.WeilTwoMomentBound
import OggCES.GammaOneFrobeniusMomentData
import OggCES.GammaOneRationalWeilBound

/-! # A common bound for the orders of odd-order rational points at odd level -/

noncomputable section
namespace OggCES.J1.GoodReduction
open AlgebraicCurve ModularCurve CongruenceSubgroup IsLocalRing OggCES.J1.Cuspidal OggCES.WeilTwo
open P2MW.S_ModularCurve_frobeniusQuadratic_tateModule_jOne.ModularCurve.A2JOneFrobQuad

/-- One good fibre supplies a common multiple of all rational odd torsion
orders together with the complete sequence of Frobenius point-count bounds. -/
theorem exists_common_odd_order_spectrum (N : ℕ) [NeZero N] (good : ¬2 ∣ N) :
    ∃ (b : ℕ) (s : Multiset ℂ), 0 < b ∧ s.card = 2*genusFF (AlgebraicClosure ℚ) (x1FunctionFieldBar N) ∧
      (∀ z ∈ s, ‖z‖ = Real.sqrt 2) ∧ (b : ℝ) = ‖(s.map (fun z => 1-z)).prod‖ ∧
      (∀ i j : ℕ, 0 < i → 0 < j → i ∣ j → tracePower s j-tracePower s i ≤ (2 : ℝ)^j-2^i) ∧
      ∀ (x : rationalJOne N) (m : ℕ), ¬2 ∣ m → m • x = 0 → addOrderOf x ∣ b := by
  obtain ⟨A, σ, lies, frob⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨2, Nat.prime_two⟩
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def Nat.prime_two lies
  let := ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat A
  have hQ := AlgebraicClosure.isAlgebraic ℚ
  have : @Algebra.IsAlgebraic ℤ (AlgebraicClosure ℚ) _ _ (Ring.toIntAlgebra _) :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := AlgebraicClosure ℚ)).mpr hQ
  obtain ⟨curve, redInputs⟩ := D1_gamma1 N A good lies
  let F := qExpFrobeniusPushforwardModL (ResidueField A) (Gamma1 N) 2
  let fixed := (F-AddMonoidHom.id _).ker
  have eqn : (fixed : Set _) = Function.fixedPoints (⇑F) := by
    ext z
    change F z-z=0 ↔ F z=z
    exact sub_eq_zero
  obtain ⟨fin, s, card, norm, size, powers⟩ := fixed_weil_root_data (ResidueField A)
    (fun a => ValuationSubring.exists_pow_prime_pow_eq_self_of_isAlgebraic A 2 a) (Gamma1 N) curve
  have : Finite fixed := @Finite.of_injective _ _ fin.to_subtype (Equiv.setCongr eqn) (Equiv.setCongr eqn).injective
  have count : Nat.card fixed = Nat.card (Function.fixedPoints (⇑F)) := Nat.card_congr (Equiv.setCongr eqn)
  have gs := genusFF_gammaH_residueField_eq_of_not_dvd N ⊥ good A lies
  rw [GammaH_bot] at gs
  let red := (reductionQExpModL A (Gamma1 N)).comp (rationalJOne N).subtype
  let spec := red.codRestrict fixed (fun x => by
    change F (red x)-red x=0
    apply sub_eq_zero.mpr
    have h := D2_gamma1 N A good lies redInputs σ frob x.val
    rw [x.property σ] at h
    exact h.symm)
  refine ⟨Nat.card fixed, s, Nat.card_pos, card.trans (congrArg (2*·) gs), norm,
    ?_, powers, fun x m odd kill => ?_⟩
  · rw [count]
    exact size
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply Subtype.ext
    apply reduction_injective good A lies odd
    · change m • (Nat.card fixed • x.val) = 0
      rw [smul_comm, show m • x.val = 0 from congrArg (rationalJOne N).subtype kill, nsmul_zero]
    · exact nsmul_zero _
    · have zero : Nat.card fixed • spec x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
      exact (map_nsmul _ _ _).trans ((congrArg fixed.subtype zero).trans (map_zero _).symm)

/-- At every odd level, the first four point counts give an upper bound for
a common multiple of all odd rational torsion orders. -/
theorem exists_common_odd_order_at_two (N : ℕ) [NeZero N] (good : ¬2 ∣ N) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤
      Real.exp ((1318*(genusFF (AlgebraicClosure ℚ) (x1FunctionFieldBar N) : ℝ)+488)/1000) ∧
      ∀ (x : rationalJOne N) (m : ℕ), ¬2 ∣ m → m • x = 0 → addOrderOf x ∣ b := by
  obtain ⟨b, s, pos, card, norm, size, powers, div⟩ := exists_common_odd_order_spectrum N good
  refine ⟨b, pos, size.trans_le (four_moment_bound s _ card norm ?_ ?_ ?_), div⟩
  · exact (powers 1 2 (by decide) (by decide) (by decide)).trans (by norm_num)
  · exact (powers 1 3 (by decide) (by decide) (by decide)).trans (by norm_num)
  · exact (powers 2 4 (by decide) (by decide) (by decide)).trans (by norm_num)

end OggCES.J1.GoodReduction
