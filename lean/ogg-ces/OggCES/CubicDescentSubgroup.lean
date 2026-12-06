import OggCES.CubicCongruenceCoordinates
import OggCES.GammaZeroDescent
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The translation quotient of Γ₀(M) when 3 divides M -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CubicCharacter CongruenceSubgroup Matrix ModularGroup ReflectedFourier
open scoped MatrixGroups

/-- Inside Γ₀(M) the group Γ₀(M) ∩ Γ⁰(3) is the kernel of b/d modulo three. -/
theorem kernel_iff {M : ℕ} (three : 3 ∣ M) (g : Gamma0 M) :
    upperCharacter M g = 1 ↔ g.val ∈ descentSubgroup M 3 := by
  have c : (g.val 1 0 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((show (3:ℤ) ∣ (M:ℤ) by exact_mod_cast three).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property)))
  have det : (g.val 0 0 : ZMod 3) * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    simpa using congrArg (Int.cast (R:=ZMod 3)) ((det_fin_two g.val.val).symm.trans g.val.property)
  have nd : (g.val 1 1 : ZMod 3) ≠ 0 := by
    intro eqn
    simp [c,eqn] at det
  constructor
  · intro eqn
    have z := congrArg Multiplicative.toAdd eqn
    rw [upperCharacter_apply three,toAdd_one] at z
    exact ⟨g.property,(mul_eq_zero.mp z).resolve_right nd⟩
  · intro mem
    apply Multiplicative.toAdd.injective
    rw [upperCharacter_apply three,mem.2,zero_mul,toAdd_one]

theorem translation_value (M : ℕ) :
    upperCharacter M (translation M) = Multiplicative.ofAdd (1:ZMod 3) := rfl

theorem translation_onto (M : ℕ) : Function.Surjective (upperCharacter M) := by
  intro a
  refine ⟨(translation M)^a.toAdd.val,?_⟩
  apply Multiplicative.toAdd.injective
  rw [map_pow,translation_value,toAdd_pow]
  simp [nsmul_eq_mul]

theorem conjugate_mem {M : ℕ} (three : 3 ∣ M) (g : Gamma0 M) (k : descentSubgroup M 3) :
    g.val*k.val*g.val⁻¹ ∈ descentSubgroup M 3 := by
  let t : Gamma0 M := ⟨k.val,k.property.1⟩
  have one := (kernel_iff three t).mpr k.property
  apply (kernel_iff three (g*t*g⁻¹)).mp
  simp [one]

/-- Conjugation by an element of the lower-level group acts on the subgroup. -/
def conjugate {M : ℕ} (three : 3 ∣ M) (g : Gamma0 M) :
    descentSubgroup M 3 →* descentSubgroup M 3 where
  toFun k := ⟨g.val*k.val*g.val⁻¹,conjugate_mem three g k⟩
  map_one' := Subtype.ext (by simp)
  map_mul' k h := Subtype.ext (by simp [mul_assoc])

/-- Coefficient conjugation acts on Γ₀(M) ∩ Γ⁰(3) by the integral reflection. -/
def reflect (M : ℕ) : descentSubgroup M 3 →* descentSubgroup M 3 where
  toFun k := ⟨conjugateMatrix k.val,(reflectGammaZero M ⟨k.val,k.property.1⟩).property,by
    change ((-(k.val 0 1):ℤ):ZMod 3) = 0
    rw [Int.cast_neg,k.property.2,neg_zero]⟩
  map_one' := Subtype.ext (map_one conjugateMatrix)
  map_mul' k h := Subtype.ext (map_mul conjugateMatrix k.val h.val)

theorem translation_cube_mem (M : ℕ) : T^3 ∈ descentSubgroup M 3 := by
  refine ⟨(Gamma0 M).pow_mem (translation M).property 3,?_⟩
  decide

theorem reflected_translation : conjugateMatrix T = T⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end OggCES.J0.CubicDescent
