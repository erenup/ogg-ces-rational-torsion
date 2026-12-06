import OggCES.UpstreamJacobianGalois
import OggCES.CompactCuspidalPrimary

/-!
# Cuspidal classes in the arithmetic Jacobian

Cuspidal divisors are degree-zero divisors supported at poles of the modular
function j. The condition can be tested before or after passing from places
of the Fourier field to closed points of the proper normalization.
-/

section
noncomputable section
namespace OggCES.J0.UpstreamModular

open AlgebraicCurve AlgebraicGeometry ModularCurve CompactWeil CompactChart GlobalTate
  NormalizedCharts FourierGalois CompactGalois

/-- Divisors of degree zero supported at poles of the specified function. -/
def poleDivisors {k F : Type*} [Field k] [Field F] [Algebra k F] (j : F) :
    AddSubgroup (Divisor.degZero (K := k) (F := F)) where
  carrier := {D | ∀ v : Place k F, 0 ≤ v.ord j → D.val v = 0}
  zero_mem' _ _ := rfl
  add_mem' {D D'} hD hD' v hv := by
    change D.val v + D'.val v = 0
    rw [hD v hv, hD' v hv, add_zero]
  neg_mem' hD v hv := neg_eq_zero.mpr (hD v hv)

/-- Images in the Picard group of degree-zero divisors supported at poles. -/
def poleClasses {k F : Type*} [Field k] [Field F] [Algebra k F] (j : F) :
    AddSubgroup (Pic0 k F) :=
  (poleDivisors (k := k) j).map (QuotientAddGroup.mk' _)

private theorem transport_poles {k F : Type*} [Field k] [Field F] [Algebra k F]
    {B C : IntermediateField k F} (h : B = C) (j : B) (x : Pic0 k B) :
    x ∈ poleClasses j ↔ pic0FieldTransport h x ∈ poleClasses (IntermediateField.equivOfEq h j) := by
  subst C
  rfl

variable (k : Type) [Field k] [CharZero k] (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N

theorem center_finite_iff (v : Place k (field k N hn)) :
    (center hn v).val ∈ Set.range (affineOpen k N hn) ↔ 0 ≤ v.ord (parameter k N hn) := by
  rw [finite_iff_order, ← center_order]
  rfl

theorem divisor_boundary_iff (D : Divisor.degZero (K := k) (F := field k N hn)) :
    divisorEquiv hn D.val ∈ boundary k N hn ↔ D ∈ poleDivisors (k := k) (parameter k N hn) := by
  rw [mem_boundary_iff]
  change _ ↔ ∀ v, 0 ≤ v.ord (parameter k N hn) → D.val v = 0
  constructor
  · intro h v hv
    rw [← divisorEquiv_apply_center hn D.val v]
    exact h _ ((center_finite_iff k N v).mpr hv)
  · intro h x hx
    obtain ⟨v, rfl⟩ := center_surjective hn x
    rw [divisorEquiv_apply_center]
    exact h v ((center_finite_iff k N v).mp hx)

theorem pic0Equiv_cuspidal (x : Pic0 k (field k N hn)) :
    x ∈ poleClasses (parameter k N hn) ↔ pic0Equiv hn x ∈ boundaryClasses N hn k := by
  rw [mem_boundaryClasses_iff]
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨divisorEquiv hn D.val, (divisor_degree hn D.val).trans D.property,
      (divisor_boundary_iff k N D).mpr hD, rfl⟩
  · rintro ⟨d, hd, hb, eqn⟩
    obtain ⟨D, rfl⟩ := (divisorEquiv (k := k) hn).surjective d
    let w : Divisor.degZero (K := k) (F := field k N hn) :=
      ⟨D, (divisor_degree hn D).symm.trans hd⟩
    refine ⟨w, (divisor_boundary_iff k N w).mp hb, (pic0Equiv hn).injective (Subtype.ext ?_)⟩
    exact eqn

/-- The j-function in the full arithmetic Fourier field before base change. -/
def rationalJ : modularFunctionFieldFull N :=
  ⟨jq, modularFunctionField_le_full N (jq_mem N)⟩

/-- The j-function in the field defining the FLT geometric Jacobian. -/
def geometricJ : modularFunctionFieldBar N :=
  (fieldEquiv Constants N).symm (parameter Constants N hn)

private theorem symm_val {K L : Type*} [Field K] [Field L] [Algebra K L]
    {B C : IntermediateField K L} (h : B = C) (x : C) :
    ((IntermediateField.equivOfEq h).symm x).val = x.val := rfl

private theorem parameter_series : (parameter k N hn).val = jqModC k :=
  (polynomialBase_X k N hn).trans (j_eq k).symm

theorem geometricJ_series : (geometricJ N).val = jqModC Constants :=
  (symm_val (geometric_field Constants N) (parameter Constants N hn)).trans
    (parameter_series Constants N)

/-- The subgroup obtained from rational or geometric places over the poles of j. -/
def cuspidalClassesOver : AddSubgroup (degreeZeroClasses k N hn) :=
  (poleClasses (k := k) (parameter k N hn)).map (pic0Equiv (k := k) hn).toAddMonoidHom

theorem cuspidalClassesOver_eq : cuspidalClassesOver k N = boundaryClasses N hn k := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (pic0Equiv_cuspidal k N y).mp hy
  · intro hx
    obtain ⟨y, rfl⟩ := (pic0Equiv (k := k) hn).surjective x
    exact ⟨y, (pic0Equiv_cuspidal k N y).mpr hx, rfl⟩

theorem jacobianEquiv_cuspidal (x : JZero N) :
    x ∈ poleClasses (geometricJ N) ↔ jacobianEquiv N x ∈ boundaryClasses N hn Constants := by
  apply (transport_poles (geometric_field Constants N) (geometricJ N) x).trans
  have h : IntermediateField.equivOfEq (geometric_field Constants N) (geometricJ N) = parameter Constants N hn :=
    (fieldEquiv Constants N).apply_symm_apply _
  rw [h]
  exact pic0Equiv_cuspidal Constants N _

/-- Rational points that admit a representative supported on geometric cusps. -/
def geometricCuspidalPoints : AddSubgroup (rationalJZero N) :=
  (poleClasses (k := Constants) (geometricJ N)).comap (rationalJZero N).subtype

/-- Rational points represented by rational degree-zero divisors on the cusps. -/
def rationalCuspidalPoints : AddSubgroup (rationalJZero N) :=
  (cuspidalClassesOver ℚ N).comap (rationalJacobianEquiv N).toAddMonoidHom

theorem rationalJacobianEquiv_pull (x : rationalJZero N) :
    degreeZeroPullback N hn (rationalJacobianEquiv N x) = jacobianEquiv N x.val := by
  let a : fixedDegreeZero N hn := ⟨jacobianEquiv N x.val, (jacobianEquiv_fixed N x.val).mp x.property⟩
  exact congrArg Subtype.val ((rationalDegreeZeroEquiv N hn).apply_symm_apply a)

theorem mem_geometricCuspidalPoints (x : rationalJZero N) :
    x ∈ geometricCuspidalPoints N ↔ rationalJacobianEquiv N x ∈ geometricBoundaryClasses N hn := by
  change x.val ∈ poleClasses (geometricJ N) ↔
    degreeZeroPullback N hn (rationalJacobianEquiv N x) ∈ boundaryClasses N hn Constants
  rw [rationalJacobianEquiv_pull]
  exact jacobianEquiv_cuspidal N x.val

theorem mem_rationalCuspidalPoints (x : rationalJZero N) :
    x ∈ rationalCuspidalPoints N ↔ rationalJacobianEquiv N x ∈ boundaryClasses N hn ℚ := by
  change rationalJacobianEquiv N x ∈ cuspidalClassesOver ℚ N ↔ _
  rw [cuspidalClassesOver_eq]

end OggCES.J0.UpstreamModular
