import OggCES.CubicTranslationCharacter
import OggCES.TowerParabolicReciprocity
import OggCES.FiniteOrbitFixedField

/-! # The arithmetic orbit of the two nonidentity cubic translates -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CongruenceSubgroup ModularGroup
open scoped MatrixGroups
local notation "A" => modularGroupAction

theorem periodic_translate {x : tower} (period : A (T^3) x=x) (i j : ℤ)
    (same : (i:ZMod 3)=j) : A (T^i) x = A (T^j) x := by
  have d : (3:ℤ) ∣ i-j := (ZMod.intCast_zmod_eq_zero_iff_dvd (i-j) 3).mp (by simp [same])
  obtain ⟨k,hk⟩ := d
  have mem : T^(3:ℤ) ∈ FiniteOrbit.stabilizer A x := by
    change A (T^(3:ℤ)) x=x
    simpa using period
  have fixed := (FiniteOrbit.stabilizer A x).zpow_mem mem k
  change A ((T^(3:ℤ))^k) x=x at fixed
  rw [show i=j+3*k by omega,zpow_add,_root_.zpow_mul,act_mul,fixed]

private theorem determinant_translate {m : ℕ+} (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    {x : tower} (level : x ∈ principalFixed m) (i : ℤ) :
    towerGalois σ (A (T^i) x) = A (T^(i*((levelDeterminant m σ).val.val:ℤ))) (towerGalois σ x) := by
  let d := levelDeterminant m σ
  let a : ℤ := d.val.val
  have rel : determinantConjugate d (T^(-i)) (T^(-(i*a))) := by
    simp [determinantConjugate,coe_T_zpow,a,mul_comm]
  change towerGalois σ (modularSlash ((T^i)⁻¹) x) = modularSlash ((T^(i*a))⁻¹) (towerGalois σ x)
  rw [← zpow_neg,← zpow_neg]
  exact tower_parabolic_zpow_reciprocity σ (-i) rel level

/-- At every principal period the determinant acts on the cubic translates
as either the identity or inversion. The two branches refer to the same σ. -/
theorem galois_permutation {x : tower} (period : A (T^3) x=x)
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (fixed : towerGalois σ x=x) :
    (towerGalois σ (A T x) = A T x ∧ towerGalois σ (A T⁻¹ x) = A T⁻¹ x) ∨
    (towerGalois σ (A T x) = A T⁻¹ x ∧ towerGalois σ (A T⁻¹ x) = A T x) := by
  obtain ⟨n,hn⟩ := exists_principal_fixed x
  let m : ℕ+ := n*3
  have level : x ∈ principalFixed m := principalFixed_le (dvd_mul_right (n:ℕ) 3) hn
  let a : ℕ := (levelDeterminant m σ).val.val
  have cop : a.Coprime 3 := (ZMod.val_coe_unit_coprime (levelDeterminant m σ)).of_dvd_right (dvd_mul_left 3 (n:ℕ))
  have nz : (a:ZMod 3) ≠ 0 := fun e ↦ ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mp cop.symm)
    ((ZMod.natCast_eq_zero_iff a 3).mp e)
  have at_power (i j : ℤ) (eqn : (i:ZMod 3)*(a:ZMod 3)=j) :
      towerGalois σ (A (T^i) x) = A (T^j) x := by
    rw [determinant_translate σ level,fixed]
    exact periodic_translate period _ _ (by simpa only [Int.cast_mul,Int.cast_natCast] using eqn)
  rcases (by decide : ∀ t : ZMod 3, t≠0 → t=1 ∨ t= -1) _ nz with plus | minus
  · exact Or.inl ⟨by simpa using at_power 1 1 (by simp [plus]),by simpa using at_power (-1) (-1) (by simp [plus])⟩
  · exact Or.inr ⟨by simpa using at_power 1 (-1) (by simp [minus]),by simpa using at_power (-1) 1 (by simp [minus])⟩

end OggCES.J0.CubicDescent
