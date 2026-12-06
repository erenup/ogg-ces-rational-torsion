import GenusZeroTorsion
import OggCES.UpstreamJacobianGalois
import OggCES.FourierAffinePicard

/-! # Unit factorization on the rational genus-zero modular curves -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open CompactWeil FourierDivisor GlobalTate ModularCurve

/-- The cusp at infinity gives a degree-zero lift of each open divisor.
If the rational Jacobian vanishes, every open divisor is principal. -/
theorem open_divisor_surjective_of_trivial_jacobian (N : ℕ) [NeZero N]
    [Subsingleton (rationalJZero N)] : Function.Surjective (openDivisor (NeZero.ne N)) := by
  let _ := (rationalJacobianEquiv N).surjective.subsingleton
  let _ := (degreeZeroClasses_surject ℚ N (NeZero.ne N)).subsingleton
  apply AddMonoidHom.range_eq_top.mp
  rw [← AffinePicard.fourier_kernel]
  exact top_unique fun _ _ ↦ Subsingleton.elim _ _

/-- Theorem C for Γ₀(N) at the fifteen genus-zero levels holds for every
exponent n. These include the base levels three and nine. -/
theorem unit_factorization_genus_zero {N : ℕ} [NeZero N] (hN : N ∈ genusZeroLevels) (n : ℕ) :
    OggCES.UnitFactorization (openDivisor (NeZero.ne N)) n := by
  let _ := jZero_subsingleton_at_genus_zero_levels hN
  have onto := open_divisor_surjective_of_trivial_jacobian N
  intro f D hd
  obtain ⟨h,rfl⟩ := onto D
  exact ⟨f-n • h,h,by simp [hd],(sub_add_cancel _ _).symm⟩

end OggCES.J0.UpstreamModular
