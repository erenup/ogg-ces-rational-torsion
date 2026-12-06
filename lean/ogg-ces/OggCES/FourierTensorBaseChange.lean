import OggCES.JFiniteExtension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Scalar extension of the rational plane model determined by the actual
Fourier functions. Tensoring the rational coordinate ring with the constants
introduces exactly the same relations as evaluating in the Laurent field. -/

section
noncomputable section

namespace OggCES.J0.FourierBaseChange
open Function TensorProduct
open scoped TensorProduct

variable (L : Type*) [Field L] [CharZero L]

/-- Change the coefficients of rational Laurent series. -/
def coefficients : LaurentSeries ℚ →+* LaurentSeries L where
  toFun x := x.map (Rat.castHom L)
  map_one' := HahnSeries.map_one (Rat.castHom L).toMonoidWithZeroHom
  map_zero' := HahnSeries.map_zero (Rat.castHom L).toZeroHom
  map_add' _ _ := HahnSeries.map_add (Rat.castHom L).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (Rat.castHom L).toNonUnitalRingHom

@[simp] theorem coefficients_apply (f : LaurentSeries ℚ) (n : ℤ) :
    (coefficients L f).coeff n = f.coeff n := rfl

theorem coefficients_asLaurent (f : IntegralFourier.K) :
    coefficients L (JFourier.asLaurent ℚ f) = JFourier.asLaurent L f := by
  have ps (a : PowerSeries ℤ) : coefficients L
      ((PowerSeries.map (Int.castRingHom ℚ) a : PowerSeries ℚ) : LaurentSeries ℚ) =
      ((PowerSeries.map (Int.castRingHom L) a : PowerSeries L) : LaurentSeries L) := by
    ext i
    rw [coefficients_apply,PowerSeries.coeff_coe,PowerSeries.coeff_coe]
    split_ifs <;> simp
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) f
  simp only [JFourier.asLaurent,RingHom.comp_apply,map_div₀,IntegralFourier.specialize_series,
    IsFractionRing.lift_algebraMap]
  exact congrArg₂ (· / ·) (ps a) (ps b)

variable (A : Subalgebra ℚ (LaurentSeries ℚ))

/-- The map induced by scalar extension and coefficientwise evaluation. -/
def realize : L ⊗[ℚ] A →ₐ[L] LaurentSeries L :=
  letI := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := L) (A := LaurentSeries L) (Subsingleton.elim _ _)
  AlgHom.liftEquiv ℚ L A (LaurentSeries L) {
    toRingHom := (coefficients L).comp A.val.toRingHom
    commutes' := fun r ↦ DFunLike.congr_fun (Subsingleton.elim
      (((coefficients L).comp A.val.toRingHom).comp (algebraMap ℚ A))
        (algebraMap ℚ (LaurentSeries L))) r }

@[simp] theorem realize_tmul (c : L) (a : A) :
    realize L A (c ⊗ₜ[ℚ] a) = c • coefficients L a.val := by
  change algebraMap L (LaurentSeries L) c * coefficients L a.val = _
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.C_mul_eq_smul

/-- Each coefficient of a putative tensor relation is a rational linear
relation on a basis of the scalar field. -/
theorem realize_injective : Injective (realize L A) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  let b := Module.Free.chooseBasis ℚ L
  obtain ⟨a,rfl⟩ := t.eq_repr_basis_left b
  have coeff_zero (n : ℤ) : ∑ i ∈ a.support, (a i : LaurentSeries ℚ).coeff n • b i = 0 := by
    have h := congrArg (fun h : LaurentSeries L ↦ h.coeff n) ht
    simp only [Finsupp.sum,map_sum,realize_tmul,HahnSeries.coeff_sum,HahnSeries.coeff_smul,
      HahnSeries.coeff_zero,coefficients_apply,smul_eq_mul,Rat.smul_def,mul_comm] at h ⊢
    exact h
  have ha : a = 0 := by
    apply Finsupp.ext
    intro i
    by_cases hi : i ∈ a.support
    · apply Subtype.ext
      apply HahnSeries.ext
      funext n
      exact (linearIndependent_iff'.mp b.linearIndependent a.support _ (coeff_zero n) i hi)
    · exact Finsupp.notMem_support_iff.mp hi
  rw [ha]
  simp

set_option synthInstance.maxHeartbeats 100000 in
/-- The image of the tensor coordinate ring is the algebra over L generated
by the same plane coordinates, with no additional equations. -/
theorem realize_range (s : Set (LaurentSeries ℚ)) :
    (realize L (Algebra.adjoin ℚ s)).range = Algebra.adjoin L ((coefficients L) '' s) := by
  let A := Algebra.adjoin ℚ s
  let B := Algebra.adjoin L ((coefficients L) '' s)
  have mem {a : LaurentSeries ℚ} (ha : a ∈ A) : coefficients L a ∈ B := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨_,hx,rfl⟩
    | algebraMap r =>
      have eqn : coefficients L (algebraMap ℚ (LaurentSeries ℚ) r) =
          algebraMap L (LaurentSeries L) (r : L) := by
        apply DFunLike.congr_fun (Subsingleton.elim
          ((coefficients L).comp (algebraMap ℚ (LaurentSeries ℚ)))
          ((algebraMap L (LaurentSeries L)).comp (Rat.castHom L))) r
      rw [eqn]
      exact B.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact B.mul_mem hx hy
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => exact by rw [map_zero]; exact B.zero_mem
    | tmul c a => exact B.smul_mem (mem a.property) c
    | add t u ht hu =>
      change realize L A (t + u) ∈ B
      rw [map_add (realize L A)]
      exact B.add_mem ht hu
  · apply Algebra.adjoin_le
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨1 ⊗ₜ[ℚ] (⟨x,Algebra.subset_adjoin hx⟩ : A), by simp⟩

/-- The affine coordinate ring of the plane parametrized by j(q), j(q^N). -/
def plane (k : Type*) [Field k] [CharZero k] (N : ℕ) (hN : N ≠ 0) :=
  Algebra.adjoin k ({JFourier.asLaurent k IntegralFourier.j,
    JFourier.asLaurent k (IntegralFourier.substitute N hN IntegralFourier.j)} : Set (LaurentSeries k))

theorem plane_range (N : ℕ) (hN : N ≠ 0) :
    (realize L (plane ℚ N hN)).range = plane L N hN := by
  unfold plane
  rw [realize_range L _]
  simp only [Set.image_insert_eq,Set.image_singleton,coefficients_asLaurent]

def planeEquiv (N : ℕ) (hN : N ≠ 0) :
    L ⊗[ℚ] (plane ℚ N hN) ≃ₐ[L] (plane L N hN) :=
  (AlgEquiv.ofInjective (realize L _) (realize_injective L _)).trans
    (Subalgebra.equivOfEq _ _ (plane_range L N hN))

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The scheme-theoretic base change of the rational affine plane image. -/
def affineBaseChange (k : Type) [Field k] [CharZero k] (N : ℕ) (hN : N ≠ 0) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ k)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (plane ℚ N hN)))) ≅
      Spec (.of (plane k N hN)) :=
  AlgebraicGeometry.pullbackSpecIso ℚ k (plane ℚ N hN) ≪≫
    Scheme.Spec.mapIso (planeEquiv k N hN).symm.toRingEquiv.toCommRingCatIso.op

open scoped IntermediateField.algebraAdjoinAdjoin

/-- Its coordinate ring acts by the inclusion in the field of rational expressions. -/
@[instance_reducible] def planeAlgebra (N : ℕ) (hN : N ≠ 0) : Algebra (plane L N hN) (JFourier.generatedField L N hN) := by
  unfold plane JFourier.generatedField
  infer_instance

/-- Its function field is the field of rational expressions in the two Laurent generators. -/
theorem plane_fractionField (N : ℕ) (hN : N ≠ 0) :
    letI := planeAlgebra L N hN
    IsFractionRing (plane L N hN) (JFourier.generatedField L N hN) := by
  unfold planeAlgebra plane JFourier.generatedField
  infer_instance

end OggCES.J0.FourierBaseChange
