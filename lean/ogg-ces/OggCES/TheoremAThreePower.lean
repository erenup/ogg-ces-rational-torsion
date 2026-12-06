import OggCES.DyadicThreePowerPrimary
import OggCES.GeometricBoundaryOrbitSum

/-! # The full rational torsion and cusp subgroups at levels 3ᵇ -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open CompactChart CompactGalois

/-- The rational cuspidal divisor classes lie in the rational part of the
geometric cuspidal group, and this whole group is torsion on the actual J₀. -/
theorem rational_cuspidal_inclusions (N : ℕ) [NeZero N] :
    rationalCuspidalPoints N ≤ geometricCuspidalPoints N ∧
      geometricCuspidalPoints N ≤ AddCommGroup.torsion (rationalJZero N) := by
  constructor
  · intro x hx
    apply (mem_geometricCuspidalPoints N x).mpr
    exact boundaryClasses_le_geometric N (NeZero.ne N) ((mem_rationalCuspidalPoints N x).mp hx)
  · intro x hx
    have h := geometric_boundary_torsion N (NeZero.ne N) ((mem_geometricCuspidalPoints N x).mp hx)
    obtain ⟨n,pos,eqn⟩ := ((AddCommGroup.mem_torsion _).mp h).exists_nsmul_eq_zero
    exact (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n,pos,(rationalJacobianEquiv N).injective (by rw [map_nsmul,map_zero,eqn])⟩)

/-- Theorem A integrally, on the actual modular Jacobian at every power of
three. All three entire subgroups agree, including the level 3⁰ = 1. -/
theorem theoremA_at_three_power (b : ℕ) :
    let N := 3^b
    AddCommGroup.torsion (rationalJZero N) = geometricCuspidalPoints N ∧
      geometricCuspidalPoints N = rationalCuspidalPoints N := by
  obtain ⟨rg,gt⟩ := rational_cuspidal_inclusions (3^b)
  have tr := torsion_eq_rational_at_three_power b
  exact ⟨le_antisymm (tr.le.trans rg) gt,le_antisymm (gt.trans tr.le) rg⟩

end OggCES.J0.UpstreamModular

