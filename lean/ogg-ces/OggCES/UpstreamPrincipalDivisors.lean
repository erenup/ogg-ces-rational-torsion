import OggCES.UpstreamDivisorComparison
import OggCES.CompactProductFormula

/-! Principal divisors in the function-field description of the modular Jacobian. -/

section
noncomputable section
namespace OggCES.J0.UpstreamModular

open AlgebraicCurve AlgebraicGeometry CompactWeil NormalizedCharts GlobalTate
variable (k : Type) [Field k] [CharZero k] {N : ℕ} (hn : N ≠ 0)

/-- The product formula for the normalized model supplies the principal
divisors required by the FLT function-field pullback. -/
theorem hasPrincipalDivisors : HasPrincipalDivisors k (field k N hn) where
  exists_divisor f hf := by
    let u := Units.mk0 f hf
    let d := fourierPrincipal k N hn (.ofMul u)
    let D := (divisorEquiv (k := k) hn).symm d
    have hd : divisorEquiv hn D = d := (divisorEquiv hn).apply_symm_apply d
    refine ⟨D, fun v ↦ ?_, ?_⟩
    · exact (divisorEquiv_apply_center hn D v).symm.trans
        ((DFunLike.congr_fun hd _).trans (center_order hn v u).symm)
    · rw [← divisor_degree hn D, hd]
      exact principal_divisor_degree_zero k N hn _

end OggCES.J0.UpstreamModular
