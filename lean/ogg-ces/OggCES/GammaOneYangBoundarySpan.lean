import OggCES.GammaOneYangHeckeNorm
import OggCES.GammaOneYangModularUnits
import OggCES.GammaOneHeckeTheta
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Rational spans of Yang divisors and the boundary Hecke operator -/

noncomputable section
namespace OggCES.J1.Yang

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.HeckeRelation
variable {N : ℕ} [NeZero N]
local notation "I" => {a : ℕ // a ∈ indices N}
local notation "ι" => rationalFunctionHom (x1FunctionField N)

/-- The principal invariant cuspidal divisor of a powered Yang factor. -/
def principalYangDivisor (odd : Odd N) (a : I) : invariantPoleDivisors N :=
  let u := basisUnit odd a
  let ex := exists_invariant_principal N u.ne_zero
  ⟨ex.choose,(fun v hv ↦ (ex.choose_spec.2.2 v).trans (rationalFunction_open_unit N odd _ _ v hv)),ex.choose_spec.2.1⟩

theorem principalYangDivisor_order (odd : Odd N) (a : I) (v : GeometricPlace N) :
    (principalYangDivisor odd a).val.val v = v.ord (ι (basisUnit odd a).val) :=
  (exists_invariant_principal N (basisUnit odd a).ne_zero).choose_spec.2.2 v

private theorem principalYangDivisor_class (odd : Odd N) (a : I) : invariantClass N (principalYangDivisor odd a) = 0 :=
  Subtype.ext (exists_invariant_principal N (basisUnit odd a).ne_zero).choose_spec.1

private def valueAt (v : GeometricPlace N) : invariantPoleDivisors N →+ ℤ where
  toFun D := D.val.val v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- An injection of the invariant cuspidal lattice into one integer coordinate
for each signed nonzero index suffices for the powered Yang divisors to span it
over the rationals. The common multiplier is the determinant of their coordinates. -/
theorem exists_multiple_sum_yang (odd : Odd N) (C : invariantPoleDivisors N →+ (I → ℤ))
    (inject : Function.Injective C) (D : invariantPoleDivisors N) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ m : I → ℤ, ∑ a : I, m a • principalYangDivisor odd a = k • D := by
  classical
  let U := principalYangDivisor odd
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
    have z : (∑ a : I, m a • U a) = 0 := inject (by
      change C (∑ a : I, m a • U a) = C 0
      rw [coords,hm,map_zero])
    apply yang_divisors_independent odd m
    intro v
    have e := congrArg (valueAt v) z
    rw [map_sum,map_zero] at e
    simp only [map_zsmul,zsmul_eq_mul,Int.cast_id] at e
    have vals (a : I) : valueAt v (U a) = v.ord (ι (basisUnit odd a).val) := principalYangDivisor_order odd a v
    simpa only [vals] using e
  have regular : M.det ≠ 0 := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col (Matrix.mulVec_injective_iff.mp inj))
  let m := M.cramer (C D)
  have scaled : (∑ a : I, m a • U a) = M.det • D := inject (by
    change C (∑ a : I, m a • U a) = C (M.det • D)
    rw [coords,map_zsmul]
    exact Matrix.mulVec_cramer M (C D))
  exact ⟨M.det,regular,m,scaled⟩

/-- Under the same coordinate bound every invariant degree-zero cuspidal
divisor represents a torsion point in the geometric Jacobian. -/
theorem cuspidal_torsion_of_yang_coordinates (odd : Odd N) (C : invariantPoleDivisors N →+ (I → ℤ))
    (inject : Function.Injective C) (D : invariantPoleDivisors N) : IsOfFinAddOrder (Pic0.mk D.val) := by
  obtain ⟨k,nz,m,multiple⟩ := exists_multiple_sum_yang odd C inject D
  have eqn := congrArg (invariantClass N) multiple
  rw [map_sum,map_zsmul] at eqn
  simp only [map_zsmul,principalYangDivisor_class,zsmul_zero,Finset.sum_const_zero] at eqn
  exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k,nz,congrArg Subtype.val eqn.symm⟩

/-- The actual good Hecke operator Θ kills the divisor of each powered Yang factor. -/
theorem theta_principal_yang_divisor {r : ℕ} [Fact r.Prime] (good : r.Coprime N) (odd : Odd N) (a : I) :
    theta good (principalYangDivisor odd a).val.val = 0 := by
  let f := basisUnit odd a
  let D := principalYangDivisor odd a
  have pow := hecke_quotient_basis_pow odd good a
  ext v
  have eqn := quotient_divisor good f D.val.val (principalYangDivisor_order odd a) v
  let o := geometricOrderHom (N:=N) v
  have h := congrArg (fun x ↦ o (.ofMul x)) pow
  rw [ofMul_pow,map_nsmul,ofMul_one,map_zero,nsmul_eq_mul] at h
  have hz : o (.ofMul (quotient good f)) = 0 :=
    (mul_eq_zero.mp h).resolve_left (Int.natCast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
  exact eqn.trans hz

/-- A bound on the rank of the rational boundary expressed by integer
coordinates gives the Hecke formula on all invariant degree-zero cusp divisors. -/
theorem theta_boundary_of_yang_coordinates {r : ℕ} [Fact r.Prime] (good : r.Coprime N) (odd : Odd N)
    (C : invariantPoleDivisors N →+ (I → ℤ)) (inject : Function.Injective C) (D : invariantPoleDivisors N) :
    theta good D.val.val = 0 := by
  let T : invariantPoleDivisors N →+ Divisor (AlgebraicClosure ℚ) (x1FunctionFieldBar N) :=
    (theta good).comp ((Divisor.degZero (K:=AlgebraicClosure ℚ) (F:=x1FunctionFieldBar N)).subtype.comp (invariantPoleDivisors N).subtype)
  obtain ⟨k,nz,m,multiple⟩ := exists_multiple_sum_yang odd C inject D
  have eqn := congrArg T multiple
  rw [map_sum,map_zsmul] at eqn
  have basis (a : I) : T (principalYangDivisor odd a) = 0 := theta_principal_yang_divisor good odd a
  simp only [map_zsmul,basis,zsmul_zero,Finset.sum_const_zero] at eqn
  ext v
  have z := DFunLike.congr_fun eqn.symm v
  simp only [Finsupp.smul_apply,zsmul_eq_mul,Int.cast_id,Finsupp.zero_apply] at z
  exact (mul_eq_zero.mp z).resolve_left nz

end OggCES.J1.Yang

