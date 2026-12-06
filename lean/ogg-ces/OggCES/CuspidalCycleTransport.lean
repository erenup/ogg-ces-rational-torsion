import OggCES.UpstreamHeckeClasses

/-! # Coefficient Galois action on actual divisors of the normalized model -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve AlgebraicGeometry ModularCurve GlobalTate NormalizedCharts
  FourierGalois CompactGalois CompactWeil CompactChart

private def equivariantCycleTransport {L : Type*} [Field L] [Algebra ℚ L]
    (S : IntermediateField ℚ (LaurentSeries ℚ)) {T : IntermediateField L (LaurentSeries L)}
    (h : laurentBaseChange L S=T) (σ : Gal(L/ℚ)) (g : SemilinearAut L T) : Prop :=
  ∀ D : Divisor L (laurentBaseChange L S), changeDivisors h (arithmeticGalois S σ • D)=g • changeDivisors h D

private theorem transport_arithmetic_cycle {L : Type*} [Field L] [Algebra ℚ L]
    (S : IntermediateField ℚ (LaurentSeries ℚ)) {T : IntermediateField L (LaurentSeries L)}
    (h : laurentBaseChange L S = T) (σ : Gal(L/ℚ)) (g : SemilinearAut L T)
    (hb : SemilinearAut.baseAut g = σ.toRingEquiv)
    (hv : ∀ t : T, (SemilinearAut.toRingAut g t).val = coeffMap σ.toRingHom t.val) :
    equivariantCycleTransport S h σ g := by
  intro D
  subst T
  have e : arithmeticGalois S σ = g := by
    apply Subtype.ext
    refine Prod.ext (RingEquiv.ext fun t ↦ ?_) ((baseAut_arithmeticGalois S σ).trans hb.symm)
    change SemilinearAut.toRingAut (arithmeticGalois S σ) t = SemilinearAut.toRingAut g t
    rw [toRingAut_arithmeticGalois]
    exact Subtype.ext ((coe_arithmeticRingAut_apply S σ t).trans (hv t).symm)
  subst g
  rfl

variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N
local notation "E" => field Constants N hn
local notation "K" => field ℚ N hn
attribute [local instance] CompactChart.fieldAlgebra CompactGalois.pointAction CompactGalois.divisorAction

private abbrev coefficientRing : CommRing Constants := (inferInstance : Field Constants).toCommRing
attribute [local instance 2500] coefficientRing

private theorem cycle_semilinear_base (σ : Gal(Constants/ℚ)) :
    SemilinearAut.baseAut (coefficientSemilinear N σ) = σ.toRingEquiv := rfl

private theorem cycle_semilinear_series (σ : Gal(Constants/ℚ)) (t : E) :
    (SemilinearAut.toRingAut (coefficientSemilinear N σ) t).val = coeffMap σ.toRingHom t.val := rfl

private theorem cycle_change_arithmetic (σ : Gal(Constants/ℚ)) :
    equivariantCycleTransport (modularFunctionFieldFull N) (geometric_field Constants N) σ (coefficientSemilinear N σ) :=
  transport_arithmetic_cycle (modularFunctionFieldFull N) (geometric_field Constants N) σ
    (coefficientSemilinear N σ) (cycle_semilinear_base N σ) (cycle_semilinear_series N σ)

private theorem intertwine_trans {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    (a : A ≃+ B) (b : B ≃+ C) (s : A → A) (t : B → B) (u : C → C)
    (atS : ∀ x, a (s x)=t (a x)) (atT : ∀ y, b (t y)=u (b y)) (x : A) :
    (a.trans b) (s x)=u ((a.trans b) x) :=
  (congrArg b (atS x)).trans (atT _)

/-- The equivalence on geometric divisors intertwines the FLT coefficient
action with the scalar-extension action on closed points. -/
theorem geometricWeil_arithmetic_smul (σ : Gal(Constants/ℚ)) (D : Divisor Constants (modularFunctionFieldBar N)) :
    geometricWeil N (arithmeticGalois (modularFunctionFieldFull N) σ • D) =
      liftConstant N hn σ • geometricWeil N D := by
  exact intertwine_trans (changeDivisors (geometric_field Constants N)) (divisorEquiv (k:=Constants) hn)
    (fun d ↦ arithmeticGalois (modularFunctionFieldFull N) σ • d)
    (fun d ↦ coefficientSemilinear N σ • d) (fun d ↦ liftConstant N hn σ • d)
    (cycle_change_arithmetic N σ) (divisorEquiv_galois N σ) D

/-- Every Galois-invariant geometric FLT divisor is the actual extension
of a rational Weil divisor of the compact normalization. -/
theorem pullback_of_arithmetic_fixed_cycle (D : Divisor Constants (modularFunctionFieldBar N))
    (fixed : ∀ σ : Gal(Constants/ℚ), arithmeticGalois (modularFunctionFieldFull N) σ • D=D) :
    ∃ B : Weil (model ℚ N hn), pullback Constants N hn B=geometricWeil N D := by
  apply exists_divisor_pullback
  intro τ
  obtain ⟨σ,_,formula⟩ := coefficients_of_automorphism N hn τ
  have lift : liftConstant N hn σ=τ := by
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext (HahnSeries.ext (funext fun i ↦ (formula x i).symm))
  rw [← lift,← geometricWeil_arithmetic_smul,fixed]

end OggCES.J0.UpstreamModular

