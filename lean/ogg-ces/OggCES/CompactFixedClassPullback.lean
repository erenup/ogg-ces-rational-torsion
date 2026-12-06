import OggCES.CompactGaloisDescent
import OggCES.CompactGaloisFibers
import OggCES.CompactGeometricDegree
import OggCES.RelativeFieldPicard

/-! The rational relative Picard group of degree zero is the fixed
subgroup of geometric degree-zero classes on the normalized modular curve. -/

section
noncomputable section
namespace OggCES.J0.CompactGalois
open AlgebraicGeometry NormalizedCharts GlobalTate CompactWeil CompactChart FourierGalois OggCES.DivisorDescent
variable (N : ℕ) (hn : N≠0)
local notation "K" => field ℚ N hn
local notation "E" => field Constants N hn
local notation "Y" => model Constants N hn
local notation "C" => model ℚ N hn
local notation "π" => closedProjection Constants N hn
local notation "pb" => pullback Constants N hn
local notation "coord" => cuspCoordinate N hn
attribute [local instance] CompactChart.fieldAlgebra pointAction divisorAction

theorem pullback_fixed (d : Weil C) (σ : Gal(E/K)) : σ • pb d = pb d := by
  ext y
  obtain ⟨x,rfl⟩ := MulAction.surjective σ y
  change (pb d) ((MulAction.toPerm σ).symm ((MulAction.toPerm σ) x)) = (pb d) (σ • x)
  rw [Equiv.symm_apply_apply,pullback_apply,pullback_apply,projection_conjugate]

theorem exists_divisor_pullback (d : Weil Y) (hd : ∀ σ : Gal(E/K), σ • d = d) :
    ∃ D : Weil C, pb D = d := by
  classical
  let pick := Function.surjInv (closedProjection_surjective Constants N hn)
  have right : Function.RightInverse pick π := Function.rightInverse_surjInv _
  have const (x y : closedPoints Y) (hxy : π x = π y) : d x = d y := by
    obtain ⟨σ,rfl⟩ := fiber_transitive N hn x y hxy
    have e := DFunLike.congr_fun (hd σ) (σ • x)
    change d ((MulAction.toPerm σ).symm ((MulAction.toPerm σ) x)) = d (σ • x) at e
    rwa [Equiv.symm_apply_apply] at e
  let D := Finsupp.ofSupportFinite (fun x ↦ d (pick x)) (by
    apply (d.support.finite_toSet.image π).subset
    intro x hx
    exact ⟨pick x,Finsupp.mem_support_iff.mpr hx,right x⟩)
  exact ⟨D,Finsupp.ext fun y ↦ const _ _ (right (π y))⟩

/-- Identification between the intrinsic principal-divisor quotient and
its Fourier presentation, acting identically on Weil representatives. -/
def fourierClasses : classGroup Constants N hn ≃+ Weil Y ⧸ (coord).principal.range :=
  QuotientAddGroup.quotientAddEquivOfEq (fourierRange N hn Constants).symm

def geometricFixed : AddSubgroup (classGroup Constants N hn) :=
  (coord).fixedClasses.comap (fourierClasses N hn).toAddMonoidHom

theorem classPullback_range : (classPullback N hn).range = geometricFixed N hn := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (principal ℚ N hn).range b
    intro σ
    change QuotientAddGroup.mk' (coord).principal.range (σ • pb d) = QuotientAddGroup.mk' (coord).principal.range (pb d)
    rw [pullback_fixed]
  · intro hc
    obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (principal Constants N hn).range c
    have inv (σ : Gal(E/K)) : σ • d - d ∈ (coord).principal.range :=
      QuotientAddGroup.eq_iff_sub_mem.mp (hc σ)
    let : IsGalois K E := isGalois_constants N hn
    obtain ⟨e,he,heq⟩ := (coord).exists_invariant_representative_of_open_stabilizer d (divisor_fixed_eventually N hn d) inv
    obtain ⟨D,hD⟩ := exists_divisor_pullback N hn e he
    refine ⟨QuotientAddGroup.mk' (principal ℚ N hn).range D,?_⟩
    apply (fourierClasses N hn).injective
    change QuotientAddGroup.mk' (coord).principal.range (pb D) = QuotientAddGroup.mk' (coord).principal.range d
    rwa [hD]

def rationalClassEquiv : classGroup ℚ N hn ≃+ geometricFixed N hn :=
  (AddMonoidHom.ofInjective (classPullback_injective N hn)).trans
    (AddEquiv.addSubgroupCongr (classPullback_range N hn))

def fixedDegreeZero : AddSubgroup (degreeZeroClasses Constants N hn) :=
  (geometricFixed N hn).comap (degreeZeroClasses Constants N hn).subtype

theorem degreeZeroPullback_range : (degreeZeroPullback N hn).range = fixedDegreeZero N hn := by
  ext c
  constructor
  · rintro ⟨x,rfl⟩
    exact (SetLike.ext_iff.mp (classPullback_range N hn) _).mp ⟨x.val,rfl⟩
  · intro hc
    obtain ⟨b,hb⟩ := (SetLike.ext_iff.mp (classPullback_range N hn) c.val).mpr hc
    obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (principal ℚ N hn).range b
    have hd := (SetLike.ext_iff.mp (degreeZeroClasses_eq_ker Constants N hn) _).mp c.property
    rw [← hb] at hd
    change degree (modelToConstants Constants N hn) (pb d) = 0 at hd
    rw [degree_pullback] at hd
    exact ⟨⟨_,⟨d,hd,rfl⟩⟩,Subtype.ext hb⟩

def rationalDegreeZeroEquiv : degreeZeroClasses ℚ N hn ≃+ fixedDegreeZero N hn :=
  (AddMonoidHom.ofInjective (degreeZeroPullback_injective N hn)).trans
    (AddEquiv.addSubgroupCongr (degreeZeroPullback_range N hn))

def relativePicardZeroFixed :
    (CurveCartier.relativeLineDegree ℚ N hn).ker ≃+ fixedDegreeZero N hn :=
  (CurveCartier.relativePicardZero ℚ N hn).symm.trans (rationalDegreeZeroEquiv N hn)

end OggCES.J0.CompactGalois
