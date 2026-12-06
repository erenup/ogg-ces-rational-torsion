import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.TensorProduct.Finite

/-! Normality after an algebraic extension of constants in characteristic
zero. Coefficients of an integral element, relative to the constant-field
basis, are traces against its dual basis. -/

section
noncomputable section

namespace OggCES.J0.NormalBaseChange

open Function TensorProduct Algebra.TensorProduct
open scoped TensorProduct nonZeroDivisors

variable (k A L : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Field L] [Algebra k L]

private theorem fractionRing_of_localization
    {R : Type*} [CommSemiring R] [NoZeroDivisors R] (S : Submonoid R)
    (T : Type*) [Semifield T] [Algebra R T] [IsLocalization S T] : IsFractionRing R T :=
  IsLocalization.of_le S R⁰
    (fun x hx ↦ mem_nonZeroDivisors_of_ne_zero <| ne_zero_of_map <|
      (IsLocalization.map_units T ⟨x, hx⟩).ne_zero)
    (fun _ hx ↦ isUnit_of_mem_nonZeroDivisors <| IsLocalization.nonZeroDivisors_le_comap S T hx)

def liftBase : A ⊗[k] L →ₐ[k] FractionRing A ⊗[k] L :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A (FractionRing A)) (AlgHom.id k L)

local instance tensorAlg : Algebra (A ⊗[k] L) (FractionRing A ⊗[k] L) :=
  (liftBase k A L).toRingHom.toAlgebra

local instance overTensor_tower : IsScalarTower A (A ⊗[k] L) (FractionRing A ⊗[k] L) :=
  IsScalarTower.of_algebraMap_eq (R := A) (S := A ⊗[k] L) (A := FractionRing A ⊗[k] L) fun a ↦ by
    change (algebraMap A (FractionRing A) a) ⊗ₜ[k] (1:L) = liftBase k A L (a ⊗ₜ[k] 1)
    simp [liftBase]

omit [IsDomain A] in
theorem tensorLocalization : IsLocalization (Algebra.algebraMapSubmonoid (A ⊗[k] L) A⁰)
    (FractionRing A ⊗[k] L) := by
  apply IsLocalization.tensorProduct_tensorProduct k L
  ext c
  change liftBase k A L (1 ⊗ₜ[k] c) = 1 ⊗ₜ[k] c
  simp [liftBase]

theorem tensorDomain [IsDomain (A ⊗[k] L)] : IsDomain (FractionRing A ⊗[k] L) := by
  let := tensorLocalization k A L
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (FractionRing A ⊗[k] L)
    (M := Algebra.algebraMapSubmonoid (A ⊗[k] L) A⁰)
  rintro _ ⟨a,ha,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ (Algebra.TensorProduct.includeLeft_injective
    (S := k) (A := A) (algebraMap k L).injective)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))

theorem tensor_isField (K M : Type*) [Field K] [Field M] [Algebra k K] [Algebra k M]
    [Algebra.IsAlgebraic k M] [IsDomain (K ⊗[k] M)] : IsField (K ⊗[k] M) :=
  (Algebra.IsIntegral.isField_iff_isField (R := K) (S := K ⊗[k] M) (algebraMap K _).injective).mp (Field.toIsField K)

section Finite
variable [CharZero k] [IsIntegrallyClosed A] [FiniteDimensional k L] [IsDomain (FractionRing A ⊗[k] L)]

/-- The tensor coordinates of an integral element with finite constant support
all belong to the initial normal domain. -/
theorem integral_coordinates (x : FractionRing A ⊗[k] L) (hx : IsIntegral A x) :
    ∃ y : A ⊗[k] L, liftBase k A L y = x := by
  classical
  let K := FractionRing A
  let E := K ⊗[k] L
  let := (tensor_isField k K L).toField
  let b := Module.finBasis k L
  let B := b.baseChange K
  let constant := Algebra.TensorProduct.includeRight (R := k) (A := K) (B := L)
  have tr (c : L) : Algebra.trace K E (constant c) = algebraMap k K (Algebra.trace k L c) := by
    change Algebra.trace K (K ⊗[k] L) (1 ⊗ₜ[k] c) = _
    rw [Algebra.trace_apply, ← Algebra.baseChange_lmul, LinearMap.trace_baseChange, Algebra.trace_apply]
  have coord (i) : Algebra.trace K E (constant (b.traceDual i) * x) = B.repr x i := by
    let f := (Algebra.trace K E).comp (Algebra.lmul K E (constant (b.traceDual i)))
    have h : f = B.coord i := by
      apply B.ext
      intro j
      change Algebra.trace K E (constant (b.traceDual i) * B j) = B.repr (B j) i
      have eb : B j = constant (b j) := b.baseChange_apply _ _
      rw [eb]
      rw [← map_mul,tr,b.trace_traceDual_mul,← eb,B.repr_self_apply]
      split <;> simp_all
    exact DFunLike.congr_fun h x
  have integr (c : L) : IsIntegral A (constant c) := by
    let φ : L →ₐ[k] E := constant
    exact ((Algebra.IsIntegral.isIntegral (R := k) c).map φ).tower_top
  have co (i) : IsIntegral A (B.repr x i) := by
    rw [← coord i]
    exact Algebra.isIntegral_trace ((integr _).mul hx)
  choose a ha using fun i ↦ IsIntegrallyClosed.algebraMap_eq_of_integral (co i)
  refine ⟨∑ i, a i ⊗ₜ[k] b i, ?_⟩
  rw [map_sum,← B.sum_repr x]
  apply Finset.sum_congr rfl
  intro i _
  have basis_i : B i = (1:K) ⊗ₜ[k] b i := b.baseChange_apply _ _
  rw [basis_i,← ha i,smul_tmul',smul_eq_mul,mul_one]
  rfl

end Finite

variable {k A L}

def extendConstants (D : Type*) [CommRing D] [Algebra k D] {M : Type*} [Field M] [Algebra k M]
    (i : M →ₐ[k] L) : D ⊗[k] M →ₐ[D] D ⊗[k] L :=
  Algebra.TensorProduct.map (AlgHom.id D D) i

theorem extendConstants_injective (D : Type*) [CommRing D] [Algebra k D]
    {M : Type*} [Field M] [Algebra k M] (i : M →ₐ[k] L) : Injective (extendConstants D i) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := D) i.toLinearMap i.injective

variable (k A L) [CharZero k] [IsIntegrallyClosed A] [Algebra.IsAlgebraic k L] [IsDomain (A ⊗[k] L)]

/-- An arbitrary algebraic constant extension is handled by descending the
finite tensor expression to a finite separable subextension. -/
theorem algebraic_tensor_normal : IsIntegrallyClosed (A ⊗[k] L) := by
  classical
  let K := FractionRing A
  let := tensorDomain k A L
  let := (tensor_isField k K L).toField
  let := tensorLocalization k A L
  let : IsFractionRing (A ⊗[k] L) (K ⊗[k] L) := fractionRing_of_localization
    (Algebra.algebraMapSubmonoid (A ⊗[k] L) A⁰) _
  apply (isIntegrallyClosed_iff (K ⊗[k] L)).mpr
  intro x hx
  have integral : IsIntegral A x := isIntegral_trans x hx
  obtain ⟨n,a,c,e⟩ := x.exists_sum_tmul_eq
  let M := IntermediateField.adjoin k (Set.range c)
  let : FiniteDimensional k M := IntermediateField.finiteDimensional_adjoin (fun t _ ↦ Algebra.IsIntegral.isIntegral t)
  let f := extendConstants K M.val
  have inj := extendConstants_injective K M.val
  let : IsDomain (K ⊗[k] M) := inj.isDomain f
  let b (i : Fin n) : M := ⟨c i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  let y := ∑ i, a i ⊗ₜ[k] b i
  have eqn : f y = x := by
    rw [e]
    simp [f,y,extendConstants,b]
  have hy : IsIntegral A y := (isIntegral_algHom_iff (f.restrictScalars A) inj).mp (eqn ▸ integral)
  obtain ⟨z,hz⟩ := integral_coordinates k A M y hy
  refine ⟨extendConstants A M.val z,?_⟩
  rw [← eqn,← hz]
  change liftBase k A L (extendConstants A M.val z) = f (liftBase k A M z)
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => rfl
  | add x y hx hy => simp only [map_add,hx,hy]
end OggCES.J0.NormalBaseChange
