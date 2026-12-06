module

public import OggCES.OrbitProjectiveReciprocity
public import OggCES.FiniteLevelReciprocity
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! Integral lifts for the determinant-conjugated modular action,
including composite principal levels. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open Matrix ModularGroup
open scoped MatrixGroups

def reduceSL (N : ℕ) : SL(2,ℤ) →* SL(2,ZMod N) := SpecialLinearGroup.map (Int.castRingHom (ZMod N))

private abbrev rep (N : ℕ) := (SpecialLinearGroup.coeMonoidHom.comp (reduceSL N)).toHomUnits

private theorem matrix_iff {N : ℕ} (d : (ZMod N)ˣ) (γ δ : SL(2,ℤ)) :
    determinantConjugate d γ δ ↔
      SemiconjBy (Reciprocity.determinantDiagonal d) ((rep N δ).val) ((rep N γ).val) := by
  change _ ↔ Reciprocity.determinantDiagonal d * (reduceSL N δ).val = (reduceSL N γ).val * Reciprocity.determinantDiagonal d
  have ent (g : SL(2,ℤ)) (i j : Fin 2) : (reduceSL N g) i j = (g i j : ZMod N) := rfl
  rw [← Matrix.ext_iff]
  simp [determinantConjugate, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Reciprocity.determinantDiagonal, ent, mul_comm, eq_comm, and_assoc]

theorem determinantConjugate.mul {N : ℕ} {d : (ZMod N)ˣ} {a b c e : SL(2,ℤ)}
    (h : determinantConjugate d a b) (k : determinantConjugate d c e) :
    determinantConjugate d (a*c) (b*e) := by
  apply (matrix_iff ..).mpr
  simpa only [map_mul, Units.val_mul] using ((matrix_iff ..).mp h).mul_right ((matrix_iff ..).mp k)

theorem determinantConjugate.inv {N : ℕ} {d : (ZMod N)ˣ} {a b : SL(2,ℤ)}
    (h : determinantConjugate d a b) : determinantConjugate d a⁻¹ b⁻¹ := by
  apply (matrix_iff ..).mpr
  simpa only [map_inv] using ((matrix_iff ..).mp h).units_inv_right

/-- For every integral matrix and every unit modulo N, the determinant
conjugate at level N lifts to an integral matrix. -/
theorem exists_determinant_lift {N : ℕ} (hn : N ≠ 0) (d : (ZMod N)ˣ) (γ : SL(2,ℤ)) :
    ∃ δ, determinantConjugate d γ δ := by
  let _ : NeZero N := ⟨hn⟩
  let H : Subgroup SL(2,ℤ) := {
    carrier := {g | ∃ h, SemiconjBy (Reciprocity.determinantDiagonal d) (rep N h).val (rep N g).val}
    one_mem' := ⟨1, by simp [SemiconjBy]⟩
    mul_mem' := by rintro g h ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨a*b, by simpa only [map_mul,Units.val_mul] using ha.mul_right hb⟩
    inv_mem' := by rintro g ⟨a,ha⟩; exact ⟨a⁻¹, by simpa only [map_inv] using ha.units_inv_right⟩ }
  have all : Subgroup.closure ({S,T} : Set SL(2,ℤ)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · obtain ⟨h,_,eqn⟩ := Reciprocity.torus_lift hn d 1 1 (one_dvd _) (one_dvd _)
      refine ⟨S*h.val, (matrix_iff d _ _).mp ?_⟩
      have entry (i j : Fin 2) : (h.val i j : ZMod N) = (Reciprocity.torus d) i j :=
        congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod N) ↦ A i j) eqn
      simp [determinantConjugate, coe_S, Matrix.mul_apply, Fin.sum_univ_two,
        entry,Reciprocity.torus]
    · refine ⟨T^(d.val.val:ℤ), (matrix_iff d _ _).mp ?_⟩
      simp [determinantConjugate, coe_T_zpow, coe_T]
  rw [SpecialLinearGroup.SL2Z_generators] at all
  obtain ⟨δ,hδ⟩ := all (Subgroup.mem_top γ)
  exact ⟨δ,(matrix_iff d γ δ).mpr hδ⟩

/-- Every modular slash permutation on the N-th orbit has a determinant
conjugate which intertwines it with the actual coefficient automorphism. -/
theorem exists_permutation_slash (N : ℕ+) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (γ : SL(2,ℤ)) :
    ∃ δ : SL(2,ℤ), determinantConjugate (levelDeterminant N σ) γ δ ∧
      ∀ c : GammaZeroCosets N, OrbitReciprocity.permutation N.property (complexLift σ) (γ⁻¹ • c) =
        δ⁻¹ • OrbitReciprocity.permutation N.property (complexLift σ) c := by
  obtain ⟨δ,h⟩ := exists_determinant_lift N.property.ne' (levelDeterminant N σ) γ
  exact ⟨δ,h,permutation_slash_determinant N σ γ δ h⟩

end OggCES.J0.CongruenceFourier

