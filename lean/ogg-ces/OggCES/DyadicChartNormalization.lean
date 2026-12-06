import OggCES.DyadicQuadraticCoordinates
import Theorems.Thm_Subalgebra_eq_integralClosure_of_etale_of_span_eq_top

/-! # Normalization in a dyadic Kummer algebra -/

noncomputable section
namespace OggCES.DyadicEtaleChart
open Polynomial

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The integral chart is the entire normalization once its geometric
coordinate gives a quadratic basis over the fraction field. -/
theorem normalization_equiv_of_basis {R K A : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra K A] [Algebra R A]
    [IsScalarTower R K A] (w : R) (hu : IsUnit (1+4*w)) (y : A)
    (b : Module.Basis (Fin 2) K A) (b0 : b 0 = 1) (b1 : b 1 = y)
    (hy : y^2 + y = algebraMap R A w) :
    ∃ e : AdjoinRoot (equation w) ≃ₐ[R] integralClosure R A,
      (e (AdjoinRoot.root (equation w)) : A) = y := by
  let B := AdjoinRoot (equation w)
  let t := AdjoinRoot.root (equation w)
  have hroot : aeval y (equation w) = 0 := by
    change aeval y (X^2+(X-C w)) = 0
    rw [aeval_add, aeval_X_pow, aeval_sub, aeval_X, aeval_C, ← add_sub_assoc, hy, sub_self]
  let φ : B →ₐ[R] A := AdjoinRoot.liftAlgHom _ (Algebra.ofId R A) y hroot
  have ht : φ t = y := AdjoinRoot.liftAlgHom_root _ _ _ _
  obtain ⟨d, d0, d1⟩ := chart_basis w
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let a := d.repr x 0
    let s := d.repr x 1
    have ex : x = algebraMap R B a + algebraMap R B s * t := basis_linear_form d d0 d1 x
    have he := congrArg φ ex
    rw [hx, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, ht] at he
    have hlin : algebraMap R K a • (1:A) + algebraMap R K s • y = 0 := by
      simpa only [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply] using he.symm
    have li : LinearIndependent K ![(1:A),y] := basis_pair_independent b b0 b1
    obtain ⟨ha,hs⟩ := LinearIndependent.pair_iff.mp li (algebraMap R K a) (algebraMap R K s) hlin
    have a0 := (IsFractionRing.injective R K) (ha.trans (map_zero _).symm)
    have s0 := (IsFractionRing.injective R K) (hs.trans (map_zero _).symm)
    rw [ex, a0, s0, map_zero, zero_mul, zero_add]
  let S := φ.range
  let E : B ≃ₐ[R] S := AlgEquiv.ofInjective φ inj
  have finite : Module.Finite R B := (finite_etale w hu).2
  have et : Algebra.Etale R B := (finite_etale w hu).1
  have : Module.Finite R S := Module.Finite.equiv E.toLinearEquiv
  have : Algebra.Etale R S := Algebra.Etale.of_equiv E
  have span : Submodule.span K (S : Set A) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    fin_cases i
    · exact b0 ▸ S.one_mem
    · exact b1 ▸ (show y ∈ S from ⟨t, ht⟩)
  have integral := S.eq_integralClosure_of_etale_of_span_eq_top (K := K) span
  exact ⟨E.trans (Subalgebra.equivOfEq _ _ integral), ht⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Over a normal domain, a generic Kummer radicand in the square class
of an integral unit 1 + 4w has finite étale normalization of rank two.
Two need only be invertible in the fraction field. -/
theorem kummer_normalization {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (g h : K) (hh : h ≠ 0) (w : R) (hu : IsUnit (1+4*w))
    (hg : g = h^2 * algebraMap R K (1+4*w)) :
    let A := AdjoinRoot (X^2 - C g : K[X])
    let S := integralClosure R A
    Algebra.Etale R S ∧ Module.Finite R S ∧ Module.finrank R S = 2 ∧
      ∃ e : AdjoinRoot (equation w) ≃ₐ[R] S,
        algebraMap K A h * (1+2*(e (AdjoinRoot.root (equation w)) : A)) =
          AdjoinRoot.root (X^2 - C g : K[X]) := by
  let A := AdjoinRoot (X^2 - C g : K[X])
  obtain ⟨y, b, b0, b1, hy, hz⟩ := kummer_chart_coordinates g h hh w hg
  have hy' : y^2+y = algebraMap R A w := hy.trans (IsScalarTower.algebraMap_apply R K A w).symm
  obtain ⟨e, he⟩ := normalization_equiv_of_basis w hu y b b0 b1 hy'
  have : Algebra.Etale R (AdjoinRoot (equation w)) := (finite_etale w hu).1
  have : Module.Finite R (AdjoinRoot (equation w)) := (finite_etale w hu).2
  exact ⟨Algebra.Etale.of_equiv e, Module.Finite.equiv e.toLinearEquiv,
    e.toLinearEquiv.finrank_eq.symm.trans (rank_two w), e, he ▸ hz⟩

end OggCES.DyadicEtaleChart

