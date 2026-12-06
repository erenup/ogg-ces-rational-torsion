import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Artinian.Algebra

/-! Smoothness of finite-type Dedekind domains over a perfect field. -/

section
noncomputable section

namespace OggCES.J0.DedekindCurve

open Algebra IsLocalRing Polynomial IsLocalization
open scoped Polynomial

theorem exists_uniformizer {A : Type*} [CommRing A] [IsDedekindDomain A]
    (q : Ideal A) [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ u : A, u ≠ 0 ∧ u ∈ q ∧ maximalIdeal (Localization.AtPrime q) =
      Ideal.span {algebraMap A (Localization.AtPrime q) u} := by
  let B := Localization.AtPrime q
  have : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hq B
  obtain ⟨v,hv⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨⟨u,s⟩,hes⟩ := IsLocalization.surj q.primeCompl v
  have hu : Irreducible (algebraMap A B u) := by
    rw [← hes]
    exact (irreducible_mul_isUnit (IsLocalization.map_units B s)).mpr hv
  have hmem := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hu
  refine ⟨u,fun h ↦ hu.ne_zero (by simp [h]), ?_,hmem⟩
  apply (IsLocalization.AtPrime.to_map_mem_maximal_iff B q u).mp
  rw [hmem]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem smoothAt_nonzero (k A : Type*) [Field k] [PerfectField k] [CommRing A] [IsDedekindDomain A]
    [Algebra k A] [FiniteType k A] (q : Ideal A) [q.IsPrime] (hq : q ≠ ⊥) :
    IsSmoothAt k q := by
  obtain ⟨u,hu,huq,hm⟩ := exists_uniformizer q hq
  have ht : Transcendental k u := fun h ↦
    (show q.IsPrime from inferInstance).ne_top <| q.eq_top_of_isUnit_mem huq <|
      IsArtinianRing.isUnit_of_isIntegral_of_nonZeroDivisor h.isIntegral (mem_nonZeroDivisors_of_ne_zero hu)
  let f := aeval (R := k) u
  let : Algebra k[X] A := f.toAlgebra
  have hx : algebraMap k[X] A X = u := aeval_X _
  let : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun _ ↦ (f.commutes _).symm
  have hf : Function.Injective (algebraMap k[X] A) := transcendental_iff_injective.mp ht
  let : Module.IsTorsionFree k[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let : FiniteType k[X] A := .of_restrictScalars_finiteType k _ _
  let : FinitePresentation k[X] A := FinitePresentation.of_finiteType.mp inferInstance
  let p : Ideal k[X] := Ideal.span {X}
  let : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  let : q.LiesOver p := by
    constructor
    apply Ideal.IsMaximal.eq_of_le inferInstance (show (q.under k[X]).IsPrime from inferInstance).ne_top
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change algebraMap k[X] A X ∈ q
    rwa [hx]
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) := Localization.AtPrime.algebraOfLiesOver p q
  let : IsScalarTower k[X] (Localization.AtPrime p) (Localization.AtPrime q) := inferInstance
  let : q.IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot inferInstance hq
  let : Algebra.FiniteType k[X] q.ResidueField := FiniteType.trans (inferInstance : FiniteType k[X] A) inferInstance
  let : Module.Finite k[X] q.ResidueField := finite_of_finite_type_of_isJacobsonRing _ _
  let : Module.Finite p.ResidueField q.ResidueField := Module.Finite.of_restrictScalars_finite k[X] _ _
  let : Algebra.FiniteType k p.ResidueField := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k k[X]) inferInstance
  let : Module.Finite k p.ResidueField := finite_of_finite_type_of_isJacobsonRing _ _
  let : PerfectField p.ResidueField := Algebra.IsAlgebraic.perfectField k
  let : Algebra.IsSeparable p.ResidueField q.ResidueField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let : IsUnramifiedAt k[X] q := by
    apply (isUnramifiedAt_iff_map_eq k[X] p q).mpr
    refine ⟨inferInstance,?_⟩
    rw [Ideal.map_span,Set.image_singleton,IsScalarTower.algebraMap_apply k[X] A,hx]
    exact hm.symm
  let : IsEtaleAt k[X] q := IsEtaleAt.of_isUnramifiedAt_of_flat q
  exact Algebra.FormallySmooth.comp k k[X] (Localization.AtPrime q)

theorem smooth (k A : Type*) [Field k] [PerfectField k] [CommRing A] [IsDedekindDomain A]
    [Algebra k A] [FiniteType k A] : Algebra.Smooth k A := by
  let : FinitePresentation k A := FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr ?_),inferInstance⟩
  intro p
  change IsSmoothAt k p.asIdeal
  by_cases h : p.asIdeal = ⊥
  · let : Field (Localization.AtPrime p.asIdeal) := IsField.toField <| by
      simp [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,h]
    infer_instance
  · exact smoothAt_nonzero k A p.asIdeal h

end OggCES.J0.DedekindCurve
