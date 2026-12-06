import OggCES.DeterminantLifts
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! # The quartic character of the integral modular group -/

namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

/-- Evaluate the exponent on the two charts where the first or second entry
of the first column is a unit modulo four. -/
def quarticFormula (a b c d : ZMod 4) : ZMod 4 :=
  if a=1 ∨ a= -1 then a*(b-c)+1-a else 2+c*(d+a-1)

private theorem generator_formulas :
    ∀ a b c d : ZMod 4, a*d-b*c=1 →
      quarticFormula (-c) (-d) a b = 1 + quarticFormula a b c d ∧
      quarticFormula (a+c) (b+d) c d = 1 + quarticFormula a b c d := by decide

/-- Exponent of the multiplier of η⁶, computed from the four entries modulo four. -/
def quarticExponent (g : SL(2,ℤ)) : ZMod 4 :=
  quarticFormula (g 0 0) (g 0 1) (g 1 0) (g 1 1)

theorem quartic_one : quarticExponent 1 = 0 := by decide
theorem quartic_S : quarticExponent S = 1 := by decide
theorem quartic_T : quarticExponent T = 1 := by decide
theorem quartic_neg_one : quarticExponent (-1) = 2 := by decide

private theorem generator_mul (h : SL(2,ℤ)) :
    quarticExponent (S*h) = 1 + quarticExponent h ∧ quarticExponent (T*h) = 1 + quarticExponent h := by
  have det := congrArg (Int.cast (R:=ZMod 4)) ((det_fin_two h.val).symm.trans h.property)
  have eqn := generator_formulas (h 0 0) (h 0 1) (h 1 0) (h 1 1) (by simpa using det)
  simpa [quarticExponent,SpecialLinearGroup.coe_mul,coe_S,coe_T,Matrix.mul_apply,Fin.sum_univ_two] using eqn

private def additiveMatrices : Subgroup SL(2,ℤ) where
  carrier := {g | ∀ h, quarticExponent (g*h) = quarticExponent g + quarticExponent h}
  one_mem' := by simp [quartic_one]
  mul_mem' {g t} ag at' h := by
    change ∀ k, quarticExponent (g*k) = _ at ag
    change ∀ k, quarticExponent (t*k) = _ at at'
    rw [mul_assoc,ag,at',ag,add_assoc]
  inv_mem' {g} ag h := by
    change ∀ k, quarticExponent (g*k) = _ at ag
    have left := ag (g⁻¹*h)
    have right := ag g⁻¹
    rw [mul_inv_cancel,quartic_one] at right
    rw [mul_inv_cancel_left] at left
    linear_combination -left + right

theorem quartic_mul (g h : SL(2,ℤ)) : quarticExponent (g*h) = quarticExponent g + quarticExponent h := by
  have gen : ({S,T} : Set SL(2,ℤ)) ⊆ additiveMatrices := by
    rintro a (rfl | ha)
    · exact fun t ↦ quartic_S.symm ▸ (generator_mul t).1
    obtain rfl : a = T := ha
    exact fun t ↦ quartic_T.symm ▸ (generator_mul t).2
  have all : (⊤ : Subgroup SL(2,ℤ)) ≤ additiveMatrices := by
    rw [← SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
    exact gen
  exact (all (Set.mem_univ g) : g ∈ additiveMatrices) h

/-- The homomorphism ψ₂ in exponent coordinates. The character takes value i
on T and value −1 on the central negative identity. -/
def psiTwo : SL(2,ℤ) →* Multiplicative (ZMod 4) where
  toFun g := Multiplicative.ofAdd (quarticExponent g)
  map_one' := congrArg Multiplicative.ofAdd quartic_one
  map_mul' g h := congrArg Multiplicative.ofAdd (quartic_mul g h)

theorem quartic_principal {g : SL(2,ℤ)} (hg : g ∈ Gamma 4) : quarticExponent g = 0 := by
  obtain ⟨a,b,c,d⟩ := Gamma_mem.mp hg
  change quarticFormula _ _ _ _ = 0
  rw [a,b,c,d]
  decide

/-- A determinant twist by an odd unit t multiplies the exponent by t.
Both actions are read in the modulus-four residue group. -/
theorem quartic_determinant_twist {g h : SL(2,ℤ)} (t : (ZMod 4)ˣ)
    (a : (h 0 0 : ZMod 4) = g 0 0) (b : (h 0 1 : ZMod 4) = t*(g 0 1 : ZMod 4))
    (c : (h 1 0 : ZMod 4) = (t⁻¹:((ZMod 4)ˣ))*(g 1 0 : ZMod 4)) (d : (h 1 1 : ZMod 4) = g 1 1) :
    quarticExponent h = t*quarticExponent g := by
  have rule : ∀ (t : (ZMod 4)ˣ) (a b c d : ZMod 4), a*d-b*c=1 →
      quarticFormula a (t*b) ((t⁻¹:((ZMod 4)ˣ))*c) d = t*quarticFormula a b c d := by decide
  have det := congrArg (Int.cast (R:=ZMod 4)) ((det_fin_two g.val).symm.trans g.property)
  unfold quarticExponent
  rw [a,b,c,d]
  exact rule t _ _ _ _ (by simpa using det)

end OggCES.J0.DyadicCharacter

