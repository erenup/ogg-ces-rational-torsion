module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Flat.Basic

/-! Integral closedness under purely transcendental changes of constants. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.NormalBaseChange

open scoped TensorProduct nonZeroDivisors
open Algebra.TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- A multivariable polynomial ring in an arbitrary set of variables over
an integrally closed domain is integrally closed. -/
theorem mvPolynomial_normal (ι A : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    IsIntegrallyClosed (MvPolynomial ι A) := by
  classical
  let K := FractionRing A
  let : IsIntegrallyClosed (MvPolynomial ι K) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  suffices IsIntegrallyClosedIn (MvPolynomial ι A) (MvPolynomial ι K) from
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (MvPolynomial ι K)
  apply isIntegrallyClosedIn_iff.mpr
  refine ⟨MvPolynomial.map_injective _ (IsFractionRing.injective A K), ?_⟩
  intro p hp
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨n, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
  exact IsIntegrallyClosed.algebraMap_eq_of_integral (MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hp n)

variable (k A : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [IsIntegrallyClosed A]

/-- Adjoining rational-function constants in any number of independent
variables preserves integral closedness. -/
theorem pure_tensor_normal (ι : Type*) :
    IsIntegrallyClosed (A ⊗[k] FractionRing (MvPolynomial ι k)) := by
  let P := MvPolynomial ι k
  let F := FractionRing P
  let e : A ⊗[k] P ≃ₐ[A] MvPolynomial ι A := MvPolynomial.algebraTensorAlgEquiv k A
  let : IsDomain (A ⊗[k] P) := Function.Injective.isDomain e e.injective
  let := mvPolynomial_normal ι A
  let : IsIntegrallyClosed (A ⊗[k] P) := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  let f : A ⊗[k] P →ₐ[A] A ⊗[k] F := Algebra.TensorProduct.map (AlgHom.id A A) (IsScalarTower.toAlgHom k P F)
  let := f.toAlgebra
  let : IsScalarTower A (A ⊗[k] P) (A ⊗[k] F) := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let := IsLocalization.tensorProduct_tensorProduct_right k A (nonZeroDivisors P) F (by
    apply RingHom.ext
    intro p
    change f (1 ⊗ₜ[k] p) = 1 ⊗ₜ[k] algebraMap P F p
    rw [Algebra.TensorProduct.map_tmul]
    rfl)
  apply isIntegrallyClosed_of_isLocalization (A ⊗[k] F)
    ((nonZeroDivisors P).map (Algebra.TensorProduct.includeRight (R := k) (A := A)))
  rintro _ ⟨p,hp,rfl⟩
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  apply (map_ne_zero_iff _ (Algebra.TensorProduct.includeRight_injective (algebraMap k A).injective)).mpr
  exact mem_nonZeroDivisors_iff_ne_zero.mp hp

/-- Switching tensor factors and cancelling the intermediate change of constants. -/
def towerTensorEquiv (S L : Type*) [Field S] [Field L] [Algebra k S] [Algebra k L] [Algebra S L]
    [IsScalarTower k S L] : ((S ⊗[k] A) ⊗[S] L) ≃+* (A ⊗[k] L) :=
  (Algebra.TensorProduct.comm S _ L).toRingEquiv.trans
    ((Algebra.TensorProduct.cancelBaseChange k S L L A).toRingEquiv.trans
      (Algebra.TensorProduct.comm k L A).toRingEquiv)

/-- The integral-closedness statement needed for the algebraic step in an
intermediate tower of constants. -/
abbrev AlgebraicStep (S L : Type*) [Field S] [Field L] [Algebra k S] [Algebra S L] :=
  Algebra.IsAlgebraic S L → IsDomain (S ⊗[k] A) → IsIntegrallyClosed (S ⊗[k] A) →
  IsDomain ((S ⊗[k] A) ⊗[S] L) → IsIntegrallyClosed ((S ⊗[k] A) ⊗[S] L)

omit [IsDomain A] [IsIntegrallyClosed A] in
private theorem finish_tower (S L : Type*) [Field S] [Field L] [Algebra k S] [Algebra S L]
    [Algebra k L] [IsScalarTower k S L] [IsDomain (A ⊗[k] L)] (algebraic : AlgebraicStep k A S L)
    (hs : IsIntegrallyClosed (S ⊗[k] A)) (alg : Algebra.IsAlgebraic S L) :
    IsIntegrallyClosed (A ⊗[k] L) := by
  let e := towerTensorEquiv k A S L
  let dom := Function.Injective.isDomain e e.injective
  have domS : IsDomain (S ⊗[k] A) :=
    Function.Injective.isDomain (Algebra.TensorProduct.includeLeft :
      S ⊗[k] A →ₐ[S] (S ⊗[k] A) ⊗[S] L)
      (Algebra.TensorProduct.includeLeft_injective (algebraMap S L).injective)
  let := algebraic alg domS hs dom
  exact IsIntegrallyClosed.of_equiv e

/-- A transcendence basis reduces the problem for any constant field to the
algebraic extension above its purely transcendental subfield. -/
theorem tensor_normal_of_algebraic (L : Type*) [Field L] [Algebra k L] [IsDomain (A ⊗[k] L)]
    (algebraic : ∀ S : IntermediateField k L, AlgebraicStep k A S L) :
    IsIntegrallyClosed (A ⊗[k] L) := by
  classical
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' k L
  let S := IntermediateField.adjoin k (Set.range x)
  let p := (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) hx.1.aevalEquivField).toRingEquiv.trans
    (Algebra.TensorProduct.comm k A S).toRingEquiv
  let := pure_tensor_normal k A ι
  exact finish_tower k A S L (algebraic S) (IsIntegrallyClosed.of_equiv p) hx.isAlgebraic_field

end OggCES.J0.NormalBaseChange
