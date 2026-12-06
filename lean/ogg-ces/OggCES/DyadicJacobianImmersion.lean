import OggCES.DyadicClosedImmersion
import OggCES.DyadicJacobianClosure

/-! # A closed multiplicative subgroup in the good integral modular Jacobian -/

noncomputable section
open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra IsLocalRing
open OggCES.DyadicClosure

namespace ModularCurve
open JZeroNeronObjectAtP

/-- For a nonzero rational torsion point of the odd-level modular Jacobian
in the reduction kernel at two, the good integral model admits a closed
immersion μ₂ → J₀(N) compatible with all group laws. Its geometric generic
points are precisely the identity and the given point. -/
theorem jZero_mu_two_closedImmersion_of_reduction_eq_zero (N : ℕ) [NeZero N] (hN : ¬ 2 ∣ N)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 2)
    [CharP (ResidueField A) 2] (z : JZero N) (nz : z ≠ 0)
    (fixed : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • z = z)
    (torsion : IsOfFinAddOrder z) (red : reductionModL A N z = 0) :
    ∃ M : LevelModel N 2 A, M.toLevelData.IsJacobian ∧
      HasMuTwoImmersion (AlgebraicClosure ℚ) M.law (M.pts z).1 := by
  obtain ⟨M, hJ, p, gen, closure⟩ := jZero_mu_two_closure_of_reduction_eq_zero N hN A hA z nz fixed torsion red
  have : IsProper M.D₀.toBase := hJ.1.proper
  refine ⟨M, hJ, ?_⟩
  rw [← gen]
  exact closure.closedImmersion

end ModularCurve

