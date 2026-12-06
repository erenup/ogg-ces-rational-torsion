import OggCES.UpstreamDivisorComparison
import OggCES.UpstreamFLT.Def_ModularCurve_ArithmeticGalois
import OggCES.CompactFixedClassPullback
import OggCES.FourierConstantAction

/-!
# Rational points of the divisor-class Jacobian

The identification of normalized places with closed points respects Galois
conjugation. Passing to divisor classes identifies the fixed points in the
FLT Jacobian with degree-zero classes on the rational normalization.
-/

section
noncomputable section

namespace OggCES.J0.UpstreamModular
open AlgebraicCurve AlgebraicGeometry NormalizedCharts CompactWeil CompactChart
  FourierGalois GlobalTate CompactGalois ModularCurve

variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N
local notation "E" => field Constants N hn
local notation "K" => field ℚ N hn
local notation "Y" => model Constants N hn
local notation "A" => cuspCoordinate N hn

attribute [local instance] CompactChart.fieldAlgebra CompactGalois.pointAction CompactGalois.divisorAction

private abbrev coefficientRing : CommRing Constants := (inferInstance : Field Constants).toCommRing
attribute [local instance 2500] coefficientRing

/-- Coefficient conjugation on the normalized modular field as a semilinear automorphism. -/
def coefficientSemilinear (σ : Gal(Constants/ℚ)) : SemilinearAut Constants E :=
  ⟨((liftConstant N hn σ).toRingEquiv, σ.toRingEquiv), fun a ↦
    Subtype.ext (act_constant Constants σ.toRingEquiv a)⟩

private theorem lift_surjective (τ : Gal(E/K)) :
    ∃ σ : Gal(Constants/ℚ), liftConstant N hn σ = τ := by
  obtain ⟨σ, _, formula⟩ := coefficients_of_automorphism N hn τ
  refine ⟨σ, AlgEquiv.ext fun x ↦ Subtype.ext (HahnSeries.ext (funext fun i ↦ ?_))⟩
  exact (formula x i).symm

/-- The normalized order characterizes the Galois conjugate of a closed point. -/
theorem center_galois (σ : Gal(Constants/ℚ)) (v : Place Constants E) :
    center hn (coefficientSemilinear N σ • v) = conjugate N hn (liftConstant N hn σ) (center hn v) := by
  apply point_ext_orders
  intro w
  let τ := liftConstant N hn σ
  let u := Units.map τ.symm.toMonoidHom w
  have eqn : Units.map τ.toMonoidHom u = w := Units.ext (τ.apply_symm_apply w.val)
  rw [← eqn, CompactGalois.conjugate_order, ← center_order, ← center_order]
  exact SemilinearAut.ord_smul (coefficientSemilinear N σ) v u.val

theorem divisorEquiv_galois (σ : Gal(Constants/ℚ)) (D : Divisor Constants E) :
    divisorEquiv hn (coefficientSemilinear N σ • D) = liftConstant N hn σ • divisorEquiv hn D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h']
  | single v n =>
    simp only [SemilinearAut.smul_single]
    change Finsupp.equivMapDomain (placeEquiv hn) (Finsupp.single _ n) =
      Finsupp.equivMapDomain (MulAction.toPerm (liftConstant N hn σ))
        (Finsupp.equivMapDomain (placeEquiv hn) (Finsupp.single v n))
    simp only [Finsupp.equivMapDomain_single]
    exact congrArg (fun w ↦ Finsupp.single w n) (center_galois N σ v)

private def toFourierClasses : Pic0 Constants E →+ Weil Y ⧸ (A).principal.range :=
  (fourierClasses N hn).toAddMonoidHom.comp
    ((degreeZeroClasses Constants N hn).subtype.comp (pic0Equiv (k := Constants) hn).toAddMonoidHom)

private theorem toFourier_injective : Function.Injective (toFourierClasses N) :=
  (fourierClasses N hn).injective.comp (Subtype.val_injective.comp (pic0Equiv (k := Constants) hn).injective)

private theorem toFourier_galois (σ : Gal(Constants/ℚ)) (x : Pic0 Constants E) :
    toFourierClasses N (coefficientSemilinear N σ • x) =
      (A).conjugateClass (liftConstant N hn σ) (toFourierClasses N x) := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  change QuotientAddGroup.mk' (A).principal.range (divisorEquiv hn (coefficientSemilinear N σ • D.val)) =
    QuotientAddGroup.mk' (A).principal.range (liftConstant N hn σ • divisorEquiv hn D.val)
  exact congrArg (QuotientAddGroup.mk' (A).principal.range) (divisorEquiv_galois N σ D.val)

private theorem fixed_iff (x : Pic0 Constants E) :
    (∀ σ : Gal(Constants/ℚ), coefficientSemilinear N σ • x = x) ↔
      pic0Equiv (k := Constants) hn x ∈ fixedDegreeZero N hn := by
  constructor
  · intro fixed τ
    obtain ⟨σ, rfl⟩ := lift_surjective N τ
    exact (toFourier_galois N σ x).symm.trans (congrArg (toFourierClasses N) (fixed σ))
  · intro fixed σ
    apply toFourier_injective
    exact (toFourier_galois N σ x).trans (fixed (liftConstant N hn σ))

private theorem transport_action {k F : Type*} [Field k] [Field F] [Algebra k F]
    {B C : IntermediateField k F} (h : B = C) (g : SemilinearAut k B) (g' : SemilinearAut k C)
    (base_eq : SemilinearAut.baseAut g = SemilinearAut.baseAut g')
    (commutes : ∀ x, IntermediateField.equivOfEq h (SemilinearAut.toRingAut g x) =
      SemilinearAut.toRingAut g' (IntermediateField.equivOfEq h x)) (x : Pic0 k B) :
    pic0FieldTransport h (g • x) = g' • pic0FieldTransport h x := by
  subst C
  have e : g = g' := Subtype.ext (Prod.ext (RingEquiv.ext commutes) base_eq)
  subst g'
  rfl

private def equivariantTransport {L : Type*} [Field L] [Algebra ℚ L]
    (S : IntermediateField ℚ (LaurentSeries ℚ)) {T : IntermediateField L (LaurentSeries L)}
    (h : laurentBaseChange L S = T) (σ : Gal(L/ℚ)) (g : SemilinearAut L T) : Prop :=
  ∀ x : Pic0 L (laurentBaseChange L S), pic0FieldTransport h (σ • x) = g • pic0FieldTransport h x

private theorem transport_arithmetic {L : Type*} [Field L] [Algebra ℚ L]
    (S : IntermediateField ℚ (LaurentSeries ℚ)) {T : IntermediateField L (LaurentSeries L)}
    (h : laurentBaseChange L S = T) (σ : Gal(L/ℚ)) (g : SemilinearAut L T)
    (hb : SemilinearAut.baseAut g = σ.toRingEquiv)
    (hv : ∀ t : T, (SemilinearAut.toRingAut g t).val = coeffMap σ.toRingHom t.val) :
    equivariantTransport S h σ g := by
  intro x
  subst T
  rw [galois_smul_pic0_def]
  refine transport_action rfl (arithmeticGalois S σ) g ((baseAut_arithmeticGalois S σ).trans hb.symm) ?_ x
  intro t
  rw [toRingAut_arithmeticGalois]
  exact Subtype.ext ((coe_arithmeticRingAut_apply S σ t).trans (hv t).symm)

private theorem semilinear_series (σ : Gal(Constants/ℚ)) (t : E) :
    (SemilinearAut.toRingAut (coefficientSemilinear N σ) t).val = coeffMap σ.toRingHom t.val := rfl

private theorem semilinear_base (σ : Gal(Constants/ℚ)) :
    SemilinearAut.baseAut (coefficientSemilinear N σ) = σ.toRingEquiv := rfl

private theorem transport_coefficient (σ : Gal(Constants/ℚ)) :
    equivariantTransport (modularFunctionFieldFull N) (geometric_field Constants N) σ
      (coefficientSemilinear N σ) :=
  transport_arithmetic (modularFunctionFieldFull N) (geometric_field Constants N) σ
    (coefficientSemilinear N σ) (semilinear_base N σ) (semilinear_series N σ)

/-- The actual fixed subgroup for the FLT arithmetic action. -/
def rationalJZero : AddSubgroup (JZero N) where
  carrier := {x | ∀ σ : Gal(Constants/ℚ), σ • x = x}
  zero_mem' _ := smul_zero _
  add_mem' hx hy σ := by rw [smul_add, hx σ, hy σ]
  neg_mem' hx σ := by rw [smul_neg, hx σ]

theorem jacobianEquiv_fixed (x : JZero N) :
    x ∈ rationalJZero N ↔ jacobianEquiv N x ∈ fixedDegreeZero N hn := by
  change _ ↔ pic0Equiv (k := Constants) hn (pic0FieldTransport (geometric_field Constants N) x) ∈ fixedDegreeZero N hn
  rw [← fixed_iff]
  constructor
  · intro hx σ
    exact (transport_coefficient N σ x).symm.trans (congrArg _ (hx σ))
  · intro hx σ
    apply (pic0FieldTransport (geometric_field Constants N)).injective
    exact (transport_coefficient N σ x).trans (hx σ)

/-- Galois-fixed points in the FLT Jacobian identify additively with rational
degree-zero classes of the compact normalization at every positive level. -/
def rationalJacobianEquiv : rationalJZero N ≃+ degreeZeroClasses ℚ N hn :=
  (show rationalJZero N ≃+ fixedDegreeZero N hn from
    { toFun := fun x ↦ ⟨jacobianEquiv N x.val, (jacobianEquiv_fixed N x.val).mp x.property⟩
      invFun := fun x ↦ ⟨(jacobianEquiv N).symm x.val, (jacobianEquiv_fixed N _).mpr (by
        rw [AddEquiv.apply_symm_apply]; exact x.property)⟩
      left_inv := fun x ↦ Subtype.ext ((jacobianEquiv N).symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext ((jacobianEquiv N).apply_symm_apply x.val)
      map_add' := fun x y ↦ Subtype.ext (map_add (jacobianEquiv N) x.val y.val) }).trans
    (rationalDegreeZeroEquiv N hn).symm

end OggCES.J0.UpstreamModular
