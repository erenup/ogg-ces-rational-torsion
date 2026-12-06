import OggCES.CompactGeometricDegree
import OggCES.PrimaryAssembly

/-! Boundary-supported degree-zero classes on the normalized compact Fourier
curve and their relation to the arithmetic open Fourier divisor. -/

section
noncomputable section
namespace OggCES.J0.CompactChart
open AlgebraicGeometry IsDedekindDomain GlobalTate NormalizedCharts CompactWeil FourierGalois
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable
variable (N : ℕ) (hn : N ≠ 0)
local notation "C" => model ℚ N hn
local notation "Y" => model Constants N hn
local notation "J" => degreeZeroClasses ℚ N hn

/-- A rational divisor vanishes on the finite chart if and only if its
geometric pullback vanishes on the finite chart. -/
theorem pullback_boundary_iff (d : Weil C) :
    pullback Constants N hn d ∈ boundary Constants N hn ↔ d ∈ boundary ℚ N hn := by
  constructor
  · intro h
    apply AddMonoidHom.mem_ker.mpr
    ext v
    obtain ⟨w,hw⟩ := exists_above false Constants N hn v
    have e := DFunLike.congr_fun (AddMonoidHom.mem_ker.mp h) w
    change d (closedProjection Constants N hn (point false Constants N hn w)) = 0 at e
    rw [closedProjection_point false Constants N hn v w hw] at e
    exact e
  · intro h
    apply AddMonoidHom.mem_ker.mpr
    ext w
    let B := ring false ℚ N hn
    let A := ring false Constants N hn
    change HeightOneSpectrum A at w
    let : Module B A := (baseAlgebra false Constants N hn).toModule
    let : Module.IsTorsionFree B A := Module.isTorsionFree_iff_algebraMap_injective.mpr
      (TensorChartPlaces.inclusion_injective Constants B A (scalar false Constants N hn))
    let v := w.under B
    change d (closedProjection Constants N hn (point false Constants N hn w)) = 0
    rw [closedProjection_point false Constants N hn v w ⟨rfl⟩]
    exact DFunLike.congr_fun (AddMonoidHom.mem_ker.mp h) v

/-- Degree-zero classes represented by divisors supported over the point
at infinity of the finite morphism to the j-line. -/
def boundaryClasses (k : Type) [Field k] [CharZero k] :
    AddSubgroup (degreeZeroClasses k N hn) :=
  (classRestriction k N hn).ker.comap (degreeZeroClasses k N hn).subtype

theorem mem_boundaryClasses_iff (k : Type) [Field k] [CharZero k] (c : degreeZeroClasses k N hn) :
    c ∈ boundaryClasses N hn k ↔ ∃ d : Weil (model k N hn),
      d ∈ degreeZero k N hn ∧ d ∈ boundary k N hn ∧
        QuotientAddGroup.mk' (principal k N hn).range d = c.val := by
  have h := SetLike.ext_iff.mp (degreeZero_boundary_exact k N hn) c.val
  change (c.val ∈ (classRestriction k N hn).ker) ↔ _
  constructor
  · intro hc
    obtain ⟨d,⟨hd,hb⟩,e⟩ := h.mp ⟨c.property,hc⟩
    exact ⟨d,hd,hb,e⟩
  · rintro ⟨d,hd,hb,e⟩
    exact (h.mpr ⟨d,⟨hd,hb⟩,e⟩).2

/-- Rational degree-zero classes which become boundary-supported after
base change to the algebraic closure. -/
def geometricBoundaryClasses : AddSubgroup J :=
  (boundaryClasses N hn Constants).comap (degreeZeroPullback N hn)

theorem boundaryClasses_le_geometric :
    boundaryClasses N hn ℚ ≤ geometricBoundaryClasses N hn := by
  intro c hc
  obtain ⟨d,hd,hb,eq⟩ := (mem_boundaryClasses_iff N hn ℚ c).mp hc
  apply (mem_boundaryClasses_iff N hn Constants _).mpr
  refine ⟨pullback Constants N hn d,?_,(pullback_boundary_iff N hn d).mpr hb,?_⟩
  · exact (degree_pullback N hn d).trans hd
  · exact congrArg (classPullback N hn) eq

/-- The two principal-divisor ranges agree on the finite chart: one
uses the intrinsic scheme function field, the other integral Fourier series. -/
theorem finite_principal_range :
    ((restrict ℚ N hn).comp (principal ℚ N hn)).range = (FourierDivisor.openDivisor hn).range := by
  rw [← AffinePicard.fourier_kernel hn]
  ext d
  constructor
  · rintro ⟨f,rfl⟩
    exact pic_principal ℚ N hn f
  · intro hd
    obtain ⟨f,hf⟩ := (AffinePicard.class_zero_iff _ (field ℚ N hn) d).mp hd
    let e := Units.mapEquiv (modelFunctionField ℚ N hn).symm.toMulEquiv
    refine ⟨Additive.ofMul (e f),?_⟩
    ext v
    exact (fourierPrincipal_finite ℚ N hn f v).trans (hf v).symm

/-- Arithmetic factorization of the actual open Fourier divisor yields
the three equal primary subgroups in the genuine degree-zero Weil class group. -/
theorem three_primary_of_fourier_factorization {p : ℕ} (hp : p.Prime)
    (fac : OggCES.UnitFactorization (FourierDivisor.openDivisor hn) p) :
    let P := AddCommGroup.primaryComponent J p
    AddCommGroup.torsion J ⊓ P = geometricBoundaryClasses N hn ⊓ P ∧
      geometricBoundaryClasses N hn ⊓ P = boundaryClasses N hn ℚ ⊓ P := by
  dsimp only
  have f : OggCES.UnitFactorization ((restrict ℚ N hn).comp (principal ℚ N hn)) p := by
    rw [OggCES.factorization_iff_saturated _ hp.ne_zero,finite_principal_range]
    exact (OggCES.factorization_iff_saturated _ hp.ne_zero).mp fac
  have primary : AddCommGroup.primaryComponent J p ≤ boundaryClasses N hn ℚ := by
    rintro c ⟨k,hk⟩
    have hc : c.val ∈ AddCommGroup.primaryComponent (classGroup ℚ N hn) p :=
      ⟨k,congrArg Subtype.val hk⟩
    change c.val ∈ (classRestriction ℚ N hn).ker
    rw [localization_exact]
    exact OggCES.primary_le_cuspidal_of_factorization _ _ hp.ne_zero f hc
  have torsion : AddCommGroup.primaryComponent J p ≤ AddCommGroup.torsion J := by
    rintro c ⟨k,hk⟩
    exact (AddCommGroup.mem_torsion c).mpr ((isOfFinAddOrder_iff_nsmul_eq_zero).mpr
      ⟨p ^ k,pow_pos hp.pos _,hk⟩)
  rw [inf_eq_right.mpr torsion,inf_eq_right.mpr (primary.trans (boundaryClasses_le_geometric N hn)),
    inf_eq_right.mpr primary]
  exact ⟨rfl,rfl⟩

end OggCES.J0.CompactChart
