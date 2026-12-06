module
public import OggCES.PrincipalDeterminantAction
public import OggCES.TowerParabolicReciprocity

/-! Absolute Galois and the cyclotomic determinant on the full congruence Fourier tower. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open CongruenceSubgroup
open scoped MatrixGroups
attribute [local instance] Gamma_normal

/-- At every positive level, conjugating coefficients transforms the slash
action by the cyclotomic determinant, including all mixed principal levels. -/
theorem full_reciprocity_at_level {m : ℕ+} (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    {g h : SL(2,ℤ)} (rel : determinantConjugate (levelDeterminant m σ) g h)
    {x : tower} (hx : x ∈ principalFixed m) :
    towerGalois σ (modularSlash g x) = modularSlash h (towerGalois σ x) :=
  tower_reciprocity_of_parabolic σ
    (fun _ test u ↦ tower_parabolic_inv_reciprocity σ test u.property) rel ⟨x,hx⟩

/-- The cyclotomic reciprocity formula for the entire congruence completion
acting on every element of the full union of principal layers. -/
theorem full_tower_reciprocity (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    (s : completedGroup) (x : tower) :
    towerGalois σ (completedSlash s x) =
      completedSlash (determinantTwist σ s) (towerGalois σ x) := by
  obtain ⟨m,hx⟩ := exists_principal_fixed x
  rw [completedSlash_at_level s hx (liftAt_represents s m),
    completedSlash_at_level (determinantTwist σ s) (towerGalois_mem_principalFixed σ hx)
      (g := determinantLiftAt σ s m) rfl]
  exact full_reciprocity_at_level σ (determinantLiftAt_spec σ s m) hx

end OggCES.J0.CongruenceFourier
