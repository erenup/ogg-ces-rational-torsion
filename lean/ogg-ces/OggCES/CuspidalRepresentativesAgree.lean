import OggCES.CuspidalCycleTransport
import OggCES.CuspidalFourierCoordinates
import OggCES.OpenFactorizationFromPrimary
import OggCES.GenusOnePrimeTorsion

/-! # Rational and geometric cuspidal representatives on the actual Jacobian -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve AlgebraicGeometry ModularCurve GlobalTate NormalizedCharts
  FourierGalois CompactGalois CompactWeil CompactChart CompactHecke
attribute [local instance] CompactChart.fieldAlgebra CompactGalois.pointAction CompactGalois.divisorAction

variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N

/-- A Galois-invariant geometric cuspidal divisor representing a point gives
a rational cuspidal divisor on the compact normalization, and conversely. -/
theorem mem_rationalCuspidalPoints_iff_invariant_representative (x : rationalJZero N) :
    x∈rationalCuspidalPoints N ↔ x∈Cuspidal.rationalClasses N := by
  rw [mem_rationalCuspidalPoints,mem_boundaryClasses_iff]
  constructor
  · rintro ⟨B,deg,bound,rep⟩
    obtain ⟨D,cycle,mk⟩ := fixedPoint_of_cycle N B deg
    have pb : geometricWeil N D.val=pullback Constants N hn B := by
      rw [cycle]
      exact (geometricWeil N).apply_symm_apply _
    have bd := (geometricWeil_boundary_iff N D.val).mp
      (pb.symm ▸ (pullback_boundary_iff N hn B).mpr bound)
    have fx (σ : Gal(Constants/ℚ)) : arithmeticGalois (modularFunctionFieldFull N) σ • D.val=D.val := by
      apply (geometricWeil N).injective
      rw [geometricWeil_arithmetic_smul,pb,pullback_fixed]
    refine ⟨D,⟨bd,fx⟩,(jacobianEquiv N).injective (Subtype.ext ?_)⟩
    change (jacobianEquiv N (Pic0.mk D)).val = (jacobianEquiv N x.val).val
    exact mk.trans ((congrArg (classPullback N hn) rep).trans (congrArg Subtype.val (rationalJacobianEquiv_pull N x)))
  · rintro ⟨D,⟨bd,fx⟩,e⟩
    obtain ⟨B,pb⟩ := pullback_of_arithmetic_fixed_cycle N D.val fx
    have deg : degree (modelToConstants ℚ N hn) B=0 := by
      rw [← degree_pullback N hn,pb,degree_geometricWeil,D.property]
    have bound := (pullback_boundary_iff N hn B).mp
      (pb.symm ▸ (geometricWeil_boundary_iff N D.val).mpr bd)
    refine ⟨B,deg,bound,(classPullback_injective N hn) ?_⟩
    rw [classPullback_mk,pb,← jacobianEquiv_mk]
    change (jacobianEquiv N (Pic0.mk D)).val = _
    have eqn : Pic0.mk D=x.val := e
    rw [eqn]
    exact (congrArg Subtype.val (rationalJacobianEquiv_pull N x)).symm

/-- The known prime-level torsion computation at eleven and seventeen
gives unit-times-power factorization for every prime exponent, including
the primes dividing the corresponding rational torsion order. -/
theorem prime_factorization_at_eleven_or_seventeen {q : ℕ} (prime : q.Prime) (lev : N=11 ∨ N=17) :
    OggCES.UnitFactorization (FourierDivisor.openDivisor hn) q := by
  obtain ⟨geo,rat,_⟩ := Cuspidal.theoremA_at_eleven_or_seventeen N lev
  apply (open_factorization_iff_primary prime).mpr
  intro x hx
  apply (mem_rationalCuspidalPoints_iff_invariant_representative N x).mpr
  rw [← rat,← geo]
  change x∈AddCommGroup.torsion (rationalJZero N)
  obtain ⟨k,hk⟩ := hx
  exact (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q^k,pow_pos prime.pos _,hk⟩)

end OggCES.J0.UpstreamModular

