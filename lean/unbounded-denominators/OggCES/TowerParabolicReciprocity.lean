module

public import OggCES.MarkedTowerGeneration
public import OggCES.TowerModularCompatibility

@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups
attribute [local instance] Gamma_normal

private theorem determinant_T_residue (k m : ℕ+) (dm : (m : ℕ) ∣ (k:ℕ))
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (t : ℤ) {h : SL(2,ℤ)}
    (rel : determinantConjugate (levelDeterminant m σ) (T^t) h) :
    reduceSL m (T^(t*((levelDeterminant k σ).val.val:ℤ))) = reduceSL m h := by
  let D := levelDeterminant k σ
  let d := levelDeterminant m σ
  have res : ((D.val.val : ℕ) : ZMod m) = d.val := by
    calc
      _ = ZMod.castHom dm (ZMod m) ((D.val.val:ℕ) : ZMod k) := (map_natCast ..).symm
      _ = ZMod.castHom dm (ZMod m) D.val := by rw [ZMod.natCast_zmod_val]
      _ = _ := congrArg Units.val (levelDeterminant_compatible dm σ)
  obtain ⟨a,b,c,e⟩ := rel
  have b' : d.val * (t : ZMod m) = (h 0 1 : ZMod m) := by simpa [coe_T_zpow, d] using b
  have c' : (0 : ZMod m) = (h 1 0 : ZMod m) := by
    apply d.isUnit.mul_right_inj.mp
    simpa [coe_T_zpow,d] using c
  ext i j
  change (((T^(t*((D.val.val:ℕ):ℤ))) i j : ℤ) : ZMod m) = _
  fin_cases i <;> fin_cases j
  · simpa [coe_T_zpow,reduceSL] using a
  · simpa [coe_T_zpow,reduceSL,mul_comm] using (congrArg (· * (t:ZMod m)) res).trans b'
  · simpa [coe_T_zpow,reduceSL] using c'
  · simpa [coe_T_zpow,reduceSL] using e

/-- Conjugating the integral translation on an arbitrary principal level
by a coefficient automorphism gives the determinant-twisted translation. -/
theorem tower_parabolic_zpow_reciprocity {m : ℕ+} (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (t : ℤ)
    {h : SL(2,ℤ)} (rel : determinantConjugate (levelDeterminant m σ) (T^t) h)
    {x : tower} (hx : x ∈ principalFixed m) :
    towerGalois σ (modularSlash (T^t) x) = modularSlash h (towerGalois σ x) := by
  let y := towerGalois σ x
  have hy : y ∈ principalFixed m := towerGalois_mem_principalFixed σ hx
  obtain ⟨w,v,_,ev⟩ := mem_tower.mp y.property
  let k := w*m
  let a : ℕ := (levelDeterminant k σ).val.val
  have par (n : ℕ) : (galoisCharacter (complexLift σ).toRingEquiv (integralCharacter t)).val
      (Multiplicative.ofAdd ((n:ℚ)/k)) = (integralCharacter (t*(a:ℤ))).val (Multiplicative.ofAdd ((n:ℚ)/k)) := by
    rw [orbit_phase_determinant]
    change ((translationCharacter^t) _) ^ a = (translationCharacter^(t*(a:ℤ))) _
    simp only [MonoidHom.zpow_apply, _root_.zpow_mul, zpow_natCast]
  have vy : embedAt k.property (changeWidth (m:ℕ) m.property v) = y.val :=
    (embed_change w.property m.property v).trans ev
  have tr : towerGalois σ (modularSlash (T^t) x) = modularSlash (T^(t*(a:ℤ))) y := by
    rw [modularSlash_parabolic, modularSlash_parabolic]
    apply Subtype.ext
    change coefficientEquiv (complexLift σ).toRingEquiv (towerAutomorphism (integralCharacter t) x).val =
      twistEquiv (integralCharacter (t*(a:ℤ))).val y.val
    rw [coefficient_conjugates_translation]
    change twistEquiv _ y.val = _
    rw [← vy]
    exact agree_at_width k.property par _
  exact tr.trans (modularSlash_eq_of_coset hy ((matrix_class_iff _ _ _).mpr
    (determinant_T_residue k m (dvd_mul_left (m:ℕ) (w:ℕ)) σ t rel)))

theorem tower_parabolic_reciprocity {m : ℕ+} (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    {h : SL(2,ℤ)} (rel : determinantConjugate (levelDeterminant m σ) T h)
    {x : tower} (hx : x ∈ principalFixed m) :
    towerGalois σ (modularSlash T x) = modularSlash h (towerGalois σ x) := by
  simpa using tower_parabolic_zpow_reciprocity σ 1 (by simpa using rel) hx

theorem tower_parabolic_inv_reciprocity {m : ℕ+} (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    {h : SL(2,ℤ)} (rel : determinantConjugate (levelDeterminant m σ) T⁻¹ h)
    {x : tower} (hx : x ∈ principalFixed m) :
    towerGalois σ (modularSlash T⁻¹ x) = modularSlash h (towerGalois σ x) := by
  simpa using tower_parabolic_zpow_reciprocity σ (-1) (by simpa using rel) hx

end OggCES.J0.CongruenceFourier
