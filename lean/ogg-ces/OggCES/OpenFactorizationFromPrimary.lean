import OggCES.PrimaryFromOpenFactorization
import OggCES.RationalBoundaryManinDrinfeld

/-! # The converse Kummer criterion on the actual rational modular Jacobian -/

noncomputable section
namespace OggCES.J0.CompactChart
open CompactWeil GlobalTate
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

/-- A primary containment in the rational cuspidal subgroup forces saturation of the
open principal divisors. The rational cusp supplies surjectivity onto the affine Picard
group, and rational Manin–Drinfeld supplies torsion of the boundary kernel. -/
theorem open_factorization_of_primary {N p : ℕ} (np : 0 < N) (hp : p.Prime)
    (primary : AddCommGroup.primaryComponent (degreeZeroClasses ℚ N np.ne') p ≤ boundaryClasses N np.ne' ℚ) :
    OggCES.UnitFactorization (FourierDivisor.openDivisor np.ne') p := by
  let R := (classRestriction ℚ N np.ne').comp (degreeZeroClasses ℚ N np.ne').subtype
  let A := AffinePicard.picardClass (affineRing ℚ N np.ne') (field ℚ N np.ne')
  have sat := (OggCES.saturated_iff_primary_le (boundaryClasses N np.ne' ℚ)
    (CompactHecke.rational_boundary_classes_torsion np) hp).mpr primary
  rw [OggCES.factorization_iff_saturated _ hp.ne_zero,← AffinePicard.fourier_kernel]
  intro d hd
  obtain ⟨x,hx⟩ := degreeZeroClasses_surject ℚ N np.ne' (A d)
  change R x = A d at hx
  have px : p • x ∈ boundaryClasses N np.ne' ℚ := by
    change R (p • x) = 0
    rw [map_nsmul,hx,← map_nsmul]
    exact hd
  have ex : R x = 0 := sat x px
  exact hx.symm.trans ex

end OggCES.J0.CompactChart

namespace OggCES.J0.UpstreamModular

/-- At every positive level and every prime, the open-divisor factorization holds exactly
when the actual rational modular Jacobian's primary subgroup is rationally cuspidal. -/
theorem open_factorization_iff_primary {N p : ℕ} [NeZero N] (hp : p.Prime) :
    OggCES.UnitFactorization (FourierDivisor.openDivisor (NeZero.ne N)) p ↔
      AddCommGroup.primaryComponent (rationalJZero N) p ≤ rationalCuspidalPoints N := by
  constructor
  · intro fac x hx
    obtain ⟨hg,hr⟩ := primary_equalities_of_open_factorization hp fac
    have tx : x ∈ AddCommGroup.torsion (rationalJZero N) := by
      obtain ⟨k,hk⟩ := hx
      exact (AddCommGroup.mem_torsion x).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨p^k,pow_pos hp.pos k,hk⟩)
    have mem : x ∈ AddCommGroup.torsion (rationalJZero N) ⊓ AddCommGroup.primaryComponent (rationalJZero N) p := ⟨tx,hx⟩
    rw [hg,hr] at mem
    exact mem.1
  · intro hpJ
    apply CompactChart.open_factorization_of_primary (NeZero.pos N) hp
    intro y hy
    let e := rationalJacobianEquiv N
    have x : e.symm y ∈ AddCommGroup.primaryComponent _ p := by
      obtain ⟨k,hk⟩ := hy
      exact ⟨k,by rw [← map_nsmul,hk,map_zero]⟩
    have h := (mem_rationalCuspidalPoints N (e.symm y)).mp (hpJ x)
    simpa only [show rationalJacobianEquiv N = e from rfl, e.apply_symm_apply] using h

end OggCES.J0.UpstreamModular
