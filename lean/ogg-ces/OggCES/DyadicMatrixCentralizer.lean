import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # Centralizers and anticommuting matrices in dimension two -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix
open scoped MatrixGroups
variable {F : Type*} [Field F]
private abbrev M (F : Type*) := Matrix (Fin 2) (Fin 2) F

/-- The commutant of a nonscalar two-by-two matrix is spanned by that matrix and the identity. -/
theorem matrix_centralizer_pencil {X Z : Matrix (Fin 2) (Fin 2) F}
    (ns : ¬∃ a : F, X=a • 1) (comm : Commute X Z) :
    ∃ a b : F, Z=a • 1+b • X := by
  have entry (i j : Fin 2) := congrArg (fun B : M F ↦ B i j) comm.eq
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at entry
  have h0 : X 0 1*Z 1 0=Z 0 1*X 1 0 := by linear_combination entry 0 0
  have h1 : X 0 1*(Z 1 1-Z 0 0)=Z 0 1*(X 1 1-X 0 0) := by linear_combination entry 0 1
  have h2 : X 1 0*(Z 1 1-Z 0 0)=Z 1 0*(X 1 1-X 0 0) := by linear_combination -entry 1 0
  by_cases b : X 0 1≠0
  · refine ⟨Z 0 0-(Z 0 1/X 0 1)*X 0 0,Z 0 1/X 0 1,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [b] <;> first | linear_combination | linear_combination h0 | linear_combination h1
  push Not at b
  by_cases c : X 1 0≠0
  · refine ⟨Z 0 0-(Z 1 0/X 1 0)*X 0 0,Z 1 0/X 1 0,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [c] <;> first | linear_combination | linear_combination -h0 | linear_combination h2
  push Not at c
  have ne : X 1 1-X 0 0≠0 := by
    intro h
    apply ns
    refine ⟨X 0 0,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b,c,sub_eq_zero.mp h]
  have z1 : Z 0 1=0 := (mul_eq_zero.mp (by simpa only [b,zero_mul] using h1.symm)).resolve_right ne
  have z2 : Z 1 0=0 := (mul_eq_zero.mp (by simpa only [c,zero_mul] using h2.symm)).resolve_right ne
  let t := (Z 1 1-Z 0 0)/(X 1 1-X 0 0)
  refine ⟨Z 0 0-t*X 0 0,t,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b,c,z1,z2,t]
  field_simp
  ring

theorem commutant_commutes {X B C : Matrix (Fin 2) (Fin 2) F}
    (ns : ¬∃ a : F, X=a • 1) (b : Commute X B) (c : Commute X C) : Commute B C := by
  obtain ⟨u,v,e⟩ := matrix_centralizer_pencil ns c
  rw [e]
  exact ((Commute.one_right B).smul_right u).add_right (b.symm.smul_right v)

/-- The inverse of a determinant-one matrix is its trace times I minus itself. -/
theorem sl_inverse_trace (x : SL(2,F)) :
    (x⁻¹).val=x.val.trace • 1-x.val := by
  rw [SpecialLinearGroup.SL2_inv_expl,trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem trace_zero_of_anti (h2 : (2:F)≠0) {x y : SL(2,F)} (anti : y*x= -(x*y)) :
    x.val.trace=0 := by
  have flip : y*x*y⁻¹= -x := by rw [anti,neg_mul,mul_inv_cancel_right]
  have eqn := congrArg (fun g : SL(2,F) ↦ g.val.trace) flip
  change ((y.val*x.val)*(y⁻¹).val).trace=(-x.val).trace at eqn
  rw [Matrix.trace_mul_cycle,← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one,
    one_mul,Matrix.trace_neg] at eqn
  exact (mul_eq_zero.mp ((two_mul x.val.trace).trans (eq_neg_iff_add_eq_zero.mp eqn))).resolve_left h2

theorem square_neg_one_of_anti (h2 : (2:F)≠0) {x y : SL(2,F)} (anti : y*x= -(x*y)) :
    x^2= -1 := by
  have eqn : x⁻¹= -x := Subtype.ext (by rw [sl_inverse_trace,trace_zero_of_anti h2 anti]; simp)
  calc
    _ = -(x*x⁻¹) := by rw [eqn,mul_neg,neg_neg,pow_two]
    _ = _ := by rw [mul_inv_cancel]

/-- The conjugator which exchanges X and -X acts by inversion
on every determinant-one matrix commuting with X. -/
theorem inverts_commutant_of_anti (h2 : (2:F)≠0) {x y z : SL(2,F)}
    (ns : ¬ ∃ a : F, x.val=a • 1) (anti : y*x= -(x*y)) (cz : Commute x z) :
    y*z*y⁻¹=z⁻¹ := by
  obtain ⟨a,b,hz⟩ := matrix_centralizer_pencil ns (cz.map SpecialLinearGroup.coeMonoidHom)
  change z.val=a • 1+b • x.val at hz
  have flip : y*x*y⁻¹= -x := by rw [anti,neg_mul,mul_inv_cancel_right]
  have f : y.val*x.val*(y⁻¹).val = -x.val := congrArg Subtype.val flip
  have once : y.val*(y⁻¹).val=1 := congrArg Subtype.val (mul_inv_cancel y)
  have tr : z.val.trace=a+a := by
    rw [hz,trace_add,trace_smul,trace_smul,trace_zero_of_anti h2 anti]
    simp [mul_two]
  apply Subtype.ext
  change y.val*z.val*(y⁻¹).val=(z⁻¹).val
  rw [sl_inverse_trace z,tr,hz,mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,mul_one,
      Matrix.smul_mul,Matrix.smul_mul,once,f]
  rw [smul_neg,add_smul]
  abel

end OggCES.J0.DyadicCohomology

