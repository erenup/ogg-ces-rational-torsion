import OggCES.PrincipalLayerRigidity
import OggCES.MarkedTowerGeneration

/-! Extending cyclotomic determinant covariance from the projective coordinates
and the cusp translation to a full principal layer. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function ModularGroup
open scoped MatrixGroups

def liftDet (m : ℕ+) (d : (ZMod m)ˣ) (g : SL(2,ℤ)) : SL(2,ℤ) :=
  (exists_determinant_lift m.property.ne' d g).choose

private theorem liftDet_rel (m : ℕ+) (d : (ZMod m)ˣ) (g : SL(2,ℤ)) :
    determinantConjugate d g (liftDet m d g) := (exists_determinant_lift m.property.ne' d g).choose_spec

/-- The conjugated modular action on the full principal layer is independent of all lifts. -/
def determinantPrincipalAction (m : ℕ+) (d : (ZMod m)ˣ) :
    SL(2,ℤ) →* (principalFixed m ≃+* principalFixed m) where
  toFun g := principalAction m (liftDet m d g)
  map_one' := by
    rw [← map_one (principalAction m)]
    apply principalAction_eq_of_reduce
    exact (liftDet_rel m d 1).eq_reduce (show determinantConjugate d 1 1 by
      simp [determinantConjugate,Matrix.SpecialLinearGroup.coe_one])
  map_mul' g h := by
    rw [← map_mul]
    exact principalAction_eq_of_reduce ((liftDet_rel ..).eq_reduce ((liftDet_rel m d g).mul (liftDet_rel m d h)))

theorem determinantPrincipalAction_eq {m : ℕ+} {d : (ZMod m)ˣ} {g h : SL(2,ℤ)}
    (rel : determinantConjugate d g h) : determinantPrincipalAction m d g = principalAction m h := by
  change principalAction m (liftDet m d g) = principalAction m h
  exact principalAction_eq_of_reduce (m := m) (g := liftDet m d g) (h := h) ((liftDet_rel m d g).eq_reduce rel)

theorem tower_reciprocity_of_parabolic {m : ℕ+} (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    (test : ∀ h : SL(2,ℤ), determinantConjugate (levelDeterminant m σ) T⁻¹ h →
      ∀ x : principalFixed m, towerGalois σ (modularSlash T⁻¹ x.val) = modularSlash h (towerGalois σ x.val))
    {g h : SL(2,ℤ)} (rel : determinantConjugate (levelDeterminant m σ) g h) (x : principalFixed m) :
    towerGalois σ (modularSlash g x.val) = modularSlash h (towerGalois σ x.val) := by
  let d := levelDeterminant m σ
  let θ := principalGalois m σ
  let η := determinantPrincipalAction m d
  let τ := (MulAut.conj θ⁻¹).toMonoidHom.comp η
  have tg (g : SL(2,ℤ)) (x : principalFixed m) : τ g x = θ.symm (η g (θ x)) := by rfl
  have value {g h : SL(2,ℤ)} (rel : determinantConjugate d g h) (u : principalFixed m) :
      (η g u).val = modularSlash h⁻¹ u.val := by
    rw [show η g = principalAction m h from determinantPrincipalAction_eq rel]
    rfl
  have agree (g : SL(2,ℤ)) (u : principalFixed m)
      (h : towerGalois σ (modularSlash g⁻¹ u.val) =
        modularSlash (liftDet m d g)⁻¹ (towerGalois σ u.val)) : τ g u = principalAction m g u := by
    rw [tg]
    apply θ.symm_apply_eq.mpr
    apply Subtype.ext
    rw [value (liftDet_rel m d g)]
    exact h.symm
  have all : τ = principalAction m := by
    apply principal_action_rigidity
    · apply RingEquiv.ext
      intro u
      exact agree T u (test _ (liftDet_rel m d T).inv u)
    · intro a u hu
      apply agree
      let y : orbitTower := ⟨u.val.val,hu⟩
      have fixed : Subfield.inclusion orbitTower_le (orbitGalois σ y) ∈ principalFixed m :=
        orbitGalois_mem_principalFixed σ u.property
      have small := orbit_reciprocity_at_level σ a⁻¹ _ (liftDet_rel m d a).inv y fixed
      have eqn := congrArg (Subfield.inclusion orbitTower_le) small
      rw [← towerGalois_orbit, orbitRightSlash_inclusion, orbitRightSlash_inclusion, ← towerGalois_orbit] at eqn
      exact eqn
  have e := congrArg (fun ψ : SL(2,ℤ) →* (principalFixed m ≃+* principalFixed m) ↦ ψ g⁻¹ x) all
  change τ g⁻¹ x = principalAction m g⁻¹ x at e
  rw [tg] at e
  have eqn := congrArg Subtype.val (θ.symm_apply_eq.mp e)
  rw [value rel.inv] at eqn
  change modularSlash (h⁻¹)⁻¹ (towerGalois σ x.val) = towerGalois σ (modularSlash (g⁻¹)⁻¹ x.val) at eqn
  simpa only [inv_inv] using eqn.symm

end OggCES.J0.CongruenceFourier
