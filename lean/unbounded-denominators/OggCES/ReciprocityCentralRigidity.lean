module
public import OggCES.OrbitCoreFixedField
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! Central ambiguity in the determinant action is detected by translation. -/
@[expose] public section
namespace OggCES.J0.CongruenceFourier
open Matrix Matrix.SpecialLinearGroup ModularGroup CongruenceSubgroup
open scoped MatrixGroups

/-- The normal closure of the unit translation is the whole modular group. -/
theorem modular_hom_trivial_of_translation {G : Type*} [Group G]
    (f : SL(2,ℤ) →* G) (hT : f T = 1) : ∀ g, f g = 1 := by
  have rel : (S*T)^3 = S^2 := by decide
  have eqn := congrArg f rel
  simp only [map_pow, map_mul, hT, mul_one] at eqn
  have hS : f S = 1 := by
    rw [show (3:ℕ) = 2+1 by decide, pow_succ] at eqn
    exact mul_left_cancel (a := (f S)^2) (eqn.trans (mul_one _).symm)
  have all : (⊤ : Subgroup SL(2,ℤ)) ≤ f.ker := by
    rw [← _root_.SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro g (rfl | h)
    · exact hS
    · exact Set.mem_singleton_iff.mp h ▸ hT
  exact fun g ↦ all (Subgroup.mem_top g)

/-- Two actions agreeing on translation coincide if their discrepancy commutes
with the original modular action. No choice of a sign at the generator S is needed. -/
theorem modular_actions_eq_of_central_error {G : Type*} [Group G]
    (ρ τ : SL(2,ℤ) →* G) (translation : τ T = ρ T)
    (central : ∀ g h, Commute (τ g * (ρ g)⁻¹) (ρ h)) : τ = ρ := by
  let δ : SL(2,ℤ) →* G := {
    toFun g := τ g * (ρ g)⁻¹
    map_one' := by simp
    map_mul' g h := by
      have c := (central h g).inv_right.eq
      simp only [map_mul, _root_.mul_inv_rev]
      calc
        τ g * τ h * ((ρ h)⁻¹ * (ρ g)⁻¹) = τ g * ((τ h * (ρ h)⁻¹) * (ρ g)⁻¹) := by group
        _ = τ g * ((ρ g)⁻¹ * (τ h * (ρ h)⁻¹)) := congrArg (τ g * ·) c
        _ = _ := by group }
  have trivial := modular_hom_trivial_of_translation δ (by change τ T * (ρ T)⁻¹ = 1; rw [translation, mul_inv_cancel])
  ext g
  exact mul_inv_eq_one.mp (trivial g)

end OggCES.J0.CongruenceFourier
