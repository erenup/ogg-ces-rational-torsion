import OggCES.DyadicJacobianReduction

/-! # The Hecke difference on rational torsion at two -/

noncomputable section
namespace ModularCurve

open IsLocalRing

/-- The Eichler–Shimura relation specializes a rational point's Hecke difference
to zero at a good prime. It applies to rational points of arbitrary order. -/
theorem reduction_hecke_difference_of_fixed (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hN : ¬ p ∣ N) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [CharP (ResidueField A) p] (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hσ : A.IsFrobeniusAt σ p) (x : JZero N) (hx : σ • x = x) :
    reductionModL A N (heckeOperatorBar N ⟨p, Fact.out⟩ x - (p + 1) • x) = 0 := by
  let inputs := reductionInputsModL_of_not_dvd N hN A hA
  have F := reductionModL_smul_of_isFrobeniusAt N A inputs σ hσ x
  rw [hx] at F
  have ES := frobenius_frobenius_sub_heckeOperatorModL_frobenius_add_smul_eq_zero
    (ResidueField A) N hN (reductionModL A N x)
  rw [← F, ← F] at ES
  rw [map_sub, reductionModL_heckeOperatorBar N hN A hA inputs, map_nsmul, sub_eq_zero,
    add_smul, one_smul]
  let y := reductionModL A N x
  let t := heckeOperatorModL (ResidueField A) N p y
  change t = p • y + y
  calc
    t = t + (y - t + p • y) := by rw [show y - t + p • y = 0 from ES, add_zero]
    _ = p • y + y := by abel

set_option backward.isDefEq.respectTransparency.types false in
/-- At every odd level, twice the difference between `T₂` and multiplication
by three vanishes on every rational torsion point of the modular Jacobian. -/
theorem two_nsmul_hecke_difference_of_fixed (N : ℕ) [NeZero N] (hN : ¬ 2 ∣ N)
    (x : JZero N) (torsion : IsOfFinAddOrder x)
    (fixed : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • x = x) :
    2 • (heckeOperatorBar N ⟨2, Nat.prime_two⟩ x - 3 • x) = 0 := by
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨2, Nat.prime_two⟩
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def Nat.prime_two hA
  let := heckeModuleBar N
  let := smulCommClass_JZero_of_heckeOperatorsCommuteBar N (heckeOperatorsCommuteBar N)
  apply jZero_two_nsmul_eq_zero_of_reduction_eq_zero N hN A hA
  · intro τ
    have hT : τ • heckeOperatorBar N ⟨2, Nat.prime_two⟩ x = heckeOperatorBar N ⟨2, Nat.prime_two⟩ x := by
      rw [← heckeModuleBar_heckeGen_smul (heckeOperatorsCommuteBar N), smul_comm τ, fixed]
    have hm := ((DistribSMul.toAddMonoidHom (JZero N) τ).map_nsmul 3 x).trans
      (congrArg ((3 : ℕ) • ·) (fixed τ))
    rw [smul_sub, hT, show τ • ((3 : ℕ) • x) = 3 • x from hm]
  · obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp torsion
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    exact ⟨n, hn, by rw [nsmul_sub, ← map_nsmul, h, map_zero, smul_comm n (3 : ℕ), h,
      smul_zero, sub_self]⟩
  · exact reduction_hecke_difference_of_fixed N 2 hN A hA σ hσ x (fixed σ)

end ModularCurve
