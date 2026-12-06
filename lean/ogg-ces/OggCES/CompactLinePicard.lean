import OggCES.CurveLineAtlasRealization
import OggCES.CurveLineAtlasInvariance
import OggCES.CompactProductFormula
import Mathlib.Algebra.Group.TransferInstance

/-! The Picard group of the actual proper normalized curve, in terms of
isomorphism classes of locally free rank-one module sheaves. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite NormalizedCharts CompactWeil
open scoped Topology
variable (X : Scheme.{0}) [IsIntegral X]

/-- Line bundles are actual sheaves of modules over the structure sheaf
which admit rank-one local trivializations. -/
abbrev LineBundle := {M : X.Modules // Nonempty (RankOneAtlas M)}

def lineBundleIso : Setoid (LineBundle X) where
  r A B := Nonempty (A.val ≅ B.val)
  iseqv := ⟨fun A ↦ ⟨Iso.refl A.val⟩,fun ⟨e⟩ ↦ ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Isomorphism classes of line bundles on the scheme. -/
def Picard := Quotient (lineBundleIso X)

def bundleClass (M : LineBundle X) : Classes X := M.property.some.frames.classOf

/-- Two locally free rank-one module sheaves, with arbitrary choices of
local frames, have equal Cartier classes exactly when they are isomorphic. -/
theorem bundleClass_eq_iff (M P : LineBundle X) :
    bundleClass X M=bundleClass X P ↔ Nonempty (M.val ≅ P.val) := by
  let L := M.property.some
  let B := P.property.some
  constructor
  · intro h
    obtain ⟨e⟩ := L.frames.nonempty_iso_of_class_eq B.frames h
    exact ⟨L.realization ≪≫ e ≪≫ B.realization.symm⟩
  · rintro ⟨e⟩
    exact L.class_invariant B e

def LineFrames.toBundle (A : LineFrames X) : LineBundle X := ⟨A.lineSheaf,⟨A.moduleAtlas⟩⟩

theorem bundleClass_frames (A : LineFrames X) :
    bundleClass X (A.toBundle X)=A.classOf :=
  (((A.toBundle X).property.some).class_invariant A.moduleAtlas (Iso.refl _)).trans A.moduleAtlas_class

/-- For every integral scheme its real rank-one sheaf isomorphism classes
are canonically identified with Cartier divisors modulo rational functions. -/
def picardEquiv : Picard X ≃ Classes X :=
  Equiv.ofBijective
    (Quotient.lift (bundleClass X) (fun {a b} h ↦ (bundleClass_eq_iff X a b).mpr h))
    ⟨fun a b ↦ Quotient.inductionOn₂ a b (fun M P h ↦ Quotient.sound ((bundleClass_eq_iff X M P).mp h)),by
      intro t
      obtain ⟨D,rfl⟩ := QuotientGroup.mk'_surjective (principalCartier X).range t
      let E := chooseEquations X D
      exact ⟨Quotient.mk _ (E.frames.toBundle X),(bundleClass_frames X E.frames).trans E.class_frames⟩⟩

instance classCommGroup : CommGroup (Classes X) where
  toGroup := inferInstance
  mul_comm a b := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (principalCartier X).range a
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (principalCartier X).range b
    rw [← map_mul,← map_mul,mul_comm u v]

instance picardGroup : CommGroup (Picard X) := (picardEquiv X).commGroup

def picardMulEquiv : Picard X ≃* Classes X := (picardEquiv X).mulEquiv

/-- On the common refinement, the tensor product of two line bundle
trivializations has transition functions equal to the products. -/
def LineFrames.tensor (A B : LineFrames X) : LineFrames X where
  chart i := A.chart i⊓B.chart i
  mem_chart i := ⟨A.mem_chart i,B.mem_chart i⟩
  transition i j := ⟨(A.transition i j).val*(B.transition i j).val,fun y hy ↦
    (regularUnits X y).mul_mem ((A.transition i j).property y ⟨hy.1.1,hy.2.1⟩)
      ((B.transition i j).property y ⟨hy.1.2,hy.2.2⟩)⟩
  cocycle i j l := by
    change (_ * _) * (_ * _) = _ * _
    rw [mul_mul_mul_comm,A.cocycle,B.cocycle]

theorem LineFrames.tensor_class (A B : LineFrames X) :
    (A.tensor X B).classOf=A.classOf*B.classOf := by
  have e : (A.tensor X B).divisor=A.divisor*B.divisor := by
    apply Subtype.ext
    funext x
    exact map_mul (equation X x) _ _
  exact (congrArg (QuotientGroup.mk' (principalCartier X).range) e).trans (map_mul _ _ _)

def lineClass (A : LineFrames X) : Picard X := Quotient.mk _ (A.toBundle X)

/-- The group operation on actual line-bundle isomorphism classes is given
by pairwise multiplication of transition functions. -/
theorem picard_mul_frames (A B : LineFrames X) :
    lineClass X (A.tensor X B) = lineClass X A * lineClass X B := by
  apply (picardMulEquiv X).injective
  rw [map_mul]
  change bundleClass X ((A.tensor X B).toBundle X) = bundleClass X (A.toBundle X) * bundleClass X (B.toBundle X)
  rw [bundleClass_frames,bundleClass_frames,bundleClass_frames,A.tensor_class]

variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N≠0)
local notation "C" => model k N hn

/-- On the actual proper smooth normalization the intrinsic Weil divisor
class group is its Picard group of line bundles, as an additive group. -/
def normalizedPicard :
    classGroup k N hn ≃+ Additive (Picard C) :=
  (classEquiv k N hn).trans (picardMulEquiv C).symm.toAdditive

/-- Intrinsic degree on line-bundle classes, computed by the residue degrees
of the closed points of the divisor of a rational frame. -/
def lineDegree : Additive (Picard C) →+ ℤ :=
  (classDegree k N hn).comp (normalizedPicard k N hn).symm.toAddMonoidHom

/-- The subgroup of degree-zero line bundle classes of the proper curve. -/
def normalizedPicardZero : degreeZeroClasses k N hn ≃+ (lineDegree k N hn).ker where
  toFun a := ⟨normalizedPicard k N hn a.val,by
    change classDegree k N hn ((normalizedPicard k N hn).symm ((normalizedPicard k N hn) a.val)) = 0
    rw [AddEquiv.symm_apply_apply]
    exact (SetLike.ext_iff.mp (degreeZeroClasses_eq_ker k N hn) a.val).mp a.property⟩
  invFun b := ⟨(normalizedPicard k N hn).symm b.val,
    (SetLike.ext_iff.mp (degreeZeroClasses_eq_ker k N hn) _).mpr b.property⟩
  left_inv a := Subtype.ext ((normalizedPicard k N hn).symm_apply_apply a.val)
  right_inv b := Subtype.ext ((normalizedPicard k N hn).apply_symm_apply b.val)
  map_add' a b := Subtype.ext (map_add (normalizedPicard k N hn) a.val b.val)

end OggCES.J0.CurveCartier
