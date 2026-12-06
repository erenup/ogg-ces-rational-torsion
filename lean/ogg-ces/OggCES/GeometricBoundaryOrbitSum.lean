import OggCES.CompactCuspidalPrimary
import OggCES.CompactFixedClassPullback
import OggCES.RationalBoundaryManinDrinfeld
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Multiples of rational geometric boundary classes -/

noncomputable section
namespace OggCES.J0.CompactGalois
open AlgebraicGeometry NormalizedCharts GlobalTate CompactChart CompactWeil FourierGalois Filter
open scoped Topology
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable CompactChart.fieldAlgebra pointAction divisorAction

/-- The sum over the finite orbit of a divisor is invariant, remains in
any invariant additive subgroup containing it, and multiplies its fixed
class by the size of the orbit. -/
private theorem orbit_sum {G D A : Type*} [Group G] [AddCommGroup D] [AddCommGroup A]
    [DistribMulAction G D] (d : D) [Finite (MulAction.orbit G d)] (S : AddSubgroup D)
    (bd : ∀ σ : G, σ • d ∈ S) (q : D →+ A) (fixed : ∀ σ : G, q (σ • d) = q d) :
    ∃ (t : ℕ) (y : D), 0<t ∧ y ∈ S ∧ (∀ σ : G, σ • y = y) ∧ q y = t • q d := by
  classical
  let O := MulAction.orbit G d
  let _ := Fintype.ofFinite O
  let _ : Nonempty O := ⟨⟨d,MulAction.mem_orbit_self d⟩⟩
  let y := ∑ v : O, (v:D)
  refine ⟨Fintype.card O,y,Fintype.card_pos,?_,?_,?_⟩
  · apply S.sum_mem
    intro v _
    obtain ⟨σ,e⟩ := v.property
    exact e ▸ bd σ
  · intro σ
    change σ • (∑ v : O, (v:D)) = ∑ v : O, (v:D)
    rw [Finset.smul_sum]
    exact Equiv.sum_comp (MulAction.toPerm σ : Equiv.Perm O) (fun v : O ↦ (v:D))
  · have eqn (v : O) : q (v:D) = q d := by
      obtain ⟨σ,e⟩ := v.property
      exact e ▸ fixed σ
    change q (∑ v : O, (v:D)) = _
    rw [map_sum]
    simp only [eqn,Finset.sum_const,Finset.card_univ]

variable (N : ℕ) (hn : N ≠ 0)
local notation "K" => field ℚ N hn
local notation "E" => field Constants N hn
local notation "Y" => model Constants N hn
local notation "G" => Gal(E/K)
local notation "Q" => (QuotientAddGroup.mk' (AddMonoidHom.range (principal Constants N hn)))

private theorem finite_divisor_orbit (d : Weil Y) : Finite (MulAction.orbit G d) := by
  let : IsGalois K E := isGalois_constants N hn
  let H := MulAction.stabilizer G d
  have op : IsOpen (H:Set G) := H.isOpen_of_mem_nhds (g:=1) (divisor_fixed_eventually N hn d)
  let : Finite (G ⧸ H) := H.quotient_finite_of_isOpen op
  exact Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G d).symm

/-- A positive multiple of a rational class represented by geometric cusps
is represented by a rational degree-zero cusp divisor. -/
theorem geometric_boundary_multiple {c : degreeZeroClasses ℚ N hn} (hc : c ∈ geometricBoundaryClasses N hn) :
    ∃ t : ℕ, 0<t ∧ t • c ∈ boundaryClasses N hn ℚ := by
  classical
  obtain ⟨d,_,bd,rd⟩ := (mem_boundaryClasses_iff N hn Constants _).mp hc
  change Q d = classPullback N hn c.val at rd
  have isfixed : Q d ∈ geometricFixed N hn := by
    rw [rd,← classPullback_range]
    exact ⟨c.val,rfl⟩
  have fixed (σ : G) : Q (σ • d)=Q d := by
    apply (fourierClasses N hn).injective
    exact isfixed σ
  have bound (σ : G) : σ • d ∈ boundary Constants N hn := by
    apply AddMonoidHom.mem_ker.mpr
    ext w
    change d (conjugate N hn σ⁻¹ (point false Constants N hn w)) = 0
    have eqn := congrArg (fun y : closedPoints Y ↦ d y) (conjugate_chart N hn false σ⁻¹ w)
    exact eqn.trans (DFunLike.congr_fun (AddMonoidHom.mem_ker.mp bd) (chartPerm false N hn σ⁻¹ w))
  let := finite_divisor_orbit N hn d
  obtain ⟨t,y,pos,by',fy,cy⟩ := orbit_sum d (boundary Constants N hn) bound Q fixed
  obtain ⟨b,eb⟩ := exists_divisor_pullback N hn y fy
  have rat : QuotientAddGroup.mk' (principal ℚ N hn).range b = t • c.val := by
    apply classPullback_injective N hn
    rw [map_nsmul]
    change Q (pullback Constants N hn b) = t • classPullback N hn c.val
    rw [eb,cy,rd]
  have bb := (pullback_boundary_iff N hn b).mp (eb.symm ▸ by')
  refine ⟨t,pos,?_⟩
  change classRestriction ℚ N hn (t • c.val) = 0
  rw [← rat]
  change (AffinePicard.picardClass _ _) (restrict ℚ N hn b) = 0
  rw [AddMonoidHom.mem_ker.mp bb,map_zero]

/-- Rational points in the geometric cusp subgroup are torsion at every
positive level, by the orbit sum and rational Manin–Drinfeld. -/
theorem geometric_boundary_torsion : geometricBoundaryClasses N hn ≤ AddCommGroup.torsion (degreeZeroClasses ℚ N hn) := by
  intro c hc
  obtain ⟨t,tp,ht⟩ := geometric_boundary_multiple N hn hc
  have mem := CompactHecke.rational_boundary_classes_torsion (Nat.pos_of_ne_zero hn) ht
  obtain ⟨n,np,hnc⟩ := ((AddCommGroup.mem_torsion _).mp mem).exists_nsmul_eq_zero
  exact (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨n*t,Nat.mul_pos np tp,by rwa [mul_smul]⟩)

end OggCES.J0.CompactGalois

