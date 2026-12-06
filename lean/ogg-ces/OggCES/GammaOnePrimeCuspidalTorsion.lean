import OggCES.GammaOnePrimeCuspCoordinates
import OggCES.GammaOneYangIndependence
import OggCES.GammaOneYangModularUnits
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Torsion of the invariant cuspidal divisor classes of X₁(p) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.Yang
variable {p : ℕ} [Fact p.Prime]

local notation "I" => {a : ℕ // a ∈ indices p}
local notation "ι" => rationalFunctionHom (x1FunctionField p)

private def basisDivisor (odd : Odd p) (a : I) : invariantPoleDivisors p :=
  let u := basisUnit odd a
  let ex := exists_invariant_principal p u.ne_zero
  ⟨ex.choose,(fun v hv ↦ (ex.choose_spec.2.2 v).trans (rationalFunction_open_unit p odd _ _ v hv)),ex.choose_spec.2.1⟩

private theorem basisDivisor_order (odd : Odd p) (a : I) (v : GeometricPlace p) :
    (basisDivisor odd a).val.val v = v.ord (ι (basisUnit odd a).val) :=
  (exists_invariant_principal p (basisUnit odd a).ne_zero).choose_spec.2.2 v

private theorem basisDivisor_class (odd : Odd p) (a : I) : invariantClass p (basisDivisor odd a) = 0 :=
  Subtype.ext (exists_invariant_principal p (basisUnit odd a).ne_zero).choose_spec.1

private def valueAt (v : GeometricPlace p) : invariantPoleDivisors p →+ ℤ where
  toFun D := D.val.val v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- At every prime level p≥5, the class of each Galois-invariant degree-zero
cuspidal divisor is torsion. The powered Yang units supply an independent
principal divisor for each rational cusp. Cramer's rule clears the denominators. -/
theorem prime_invariant_cuspidal_torsion (large : 5 ≤ p) (D : invariantPoleDivisors p) :
    IsOfFinAddOrder (Pic0.mk D.val) := by
  classical
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let U := basisDivisor odd
  let C := primeCuspCoordinates p
  let M : Matrix I I ℤ := fun i a ↦ C (U a) i
  have coords (m : I → ℤ) : C (∑ a : I, m a • U a) = M.mulVec m := by
    funext i
    rw [map_sum,Finset.sum_apply]
    change (∑ a : I, C (m a • U a) i) = ∑ a : I, M i a * m a
    apply Finset.sum_congr rfl
    intro a _
    rw [map_zsmul,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,mul_comm]
  have inj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin.toAddMonoidHom
    apply (injective_iff_map_eq_zero _).mpr
    intro m hm
    change M.mulVec m = 0 at hm
    have z : (∑ a : I, m a • U a) = 0 := primeCuspCoordinates_injective p large (by
      change C (∑ a : I, m a • U a) = C 0
      rw [coords,hm,map_zero])
    apply yang_divisors_independent odd m
    intro v
    have e := congrArg (valueAt v) z
    rw [map_sum,map_zero] at e
    simp only [map_zsmul,zsmul_eq_mul,Int.cast_id] at e
    have vals (a : I) : valueAt v (U a) = v.ord (ι (basisUnit odd a).val) := basisDivisor_order odd a v
    simpa only [vals] using e
  have regular : M.det ≠ 0 := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col (Matrix.mulVec_injective_iff.mp inj))
  let m := M.cramer (C D)
  have scaled : (∑ a : I, m a • U a) = M.det • D := primeCuspCoordinates_injective p large (by
    change C (∑ a : I, m a • U a) = C (M.det • D)
    rw [coords,map_zsmul]
    exact Matrix.mulVec_cramer M (C D))
  have relation := congrArg (invariantClass p) scaled
  rw [map_sum,map_zsmul] at relation
  have pr (a : I) : invariantClass p (U a) = 0 := basisDivisor_class odd a
  simp only [map_zsmul,pr,zsmul_zero,Finset.sum_const_zero] at relation
  exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨M.det,regular,congrArg Subtype.val relation.symm⟩

end OggCES.J1.Cuspidal

