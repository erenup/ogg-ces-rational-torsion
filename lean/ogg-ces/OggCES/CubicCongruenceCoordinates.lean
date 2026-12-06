import OggCES.CubicCongruenceElimination

/-! # Cubic congruence characters when three divides the level

The two parabolic entries determine every character inverted by
reflection, at arbitrary composite level and arbitrary 3-adic depth. -/

namespace OggCES.J0.CubicCharacter

open Matrix CongruenceSubgroup
open scoped MatrixGroups

def coordinatePair {N : ℕ} (pos : 0 < N) (three : 3 ∣ N) : Gamma0 N →* Exponents × Exponents :=
  (upperCharacter N).prod (lowerCharacter pos three)

private theorem coordinate_generator {N : ℕ} (pos : 0 < N) (three : 3 ∣ N)
    (g : Gamma0 N) (s t : ZMod 3)
    (eval : ∀ x y, (combination pos three x y g).toAdd = x*s + y*t) :
    coordinatePair pos three g = (Multiplicative.ofAdd s, Multiplicative.ofAdd t) := by
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    change (upperCharacter N g).toAdd = s
    have h := eval 1 0
    change 1*(upperCharacter N g).toAdd + 0*(lowerCharacter pos three g).toAdd = _ at h
    simpa using h
  · apply Multiplicative.toAdd.injective
    change (lowerCharacter pos three g).toAdd = t
    have h := eval 0 1
    change 0*(upperCharacter N g).toAdd + 1*(lowerCharacter pos three g).toAdd = _ at h
    simpa using h

theorem coordinatePair_T {N : ℕ} (pos : 0 < N) (three : 3 ∣ N) :
    coordinatePair pos three (translation N) = (Multiplicative.ofAdd (1:ZMod 3),1) :=
  coordinate_generator pos three _ 1 0 (by intro x y; simp)

theorem coordinatePair_L {N : ℕ} (pos : 0 < N) (three : 3 ∣ N) :
    coordinatePair pos three (lowerGenerator N) = (1,Multiplicative.ofAdd (1:ZMod 3)) :=
  coordinate_generator pos three _ 0 1 (by intro x y; simp)

private theorem off_diagonal_of_coordinates {N : ℕ} (pos : 0 < N) (three : 3 ∣ N)
    (g : Gamma0 N) (hz : coordinatePair pos three g = 1) :
    (3:ℤ) ∣ g.val 0 1 ∧ (3:ℤ)*N ∣ g.val 1 0 := by
  have cd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property)
  have cz : (g.val 1 0 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((show (3:ℤ) ∣ N by exact_mod_cast three).trans cd)
  have det : (g.val 0 0 : ZMod 3)*g.val 1 1 - g.val 0 1*g.val 1 0 = 1 := by
    simpa using congrArg (Int.cast (R := ZMod 3)) ((det_fin_two g.val.val).symm.trans g.val.property)
  rw [cz,mul_zero,sub_zero] at det
  have ub : (upperCharacter N g).toAdd = 0 := congrArg (fun u : Exponents × Exponents ↦ u.1.toAdd) hz
  have lc : (lowerCharacter pos three g).toAdd = 0 := congrArg (fun u : Exponents × Exponents ↦ u.2.toAdd) hz
  rw [upperCharacter_apply three] at ub
  rw [lowerCharacter_apply] at lc
  have bz := (mul_eq_zero.mp ub).resolve_right (right_ne_zero_of_mul_eq_one det)
  have qz := (mul_eq_zero.mp lc).resolve_right (left_ne_zero_of_mul_eq_one det)
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp qz
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp bz,k,?_⟩
  calc g.val 1 0 = (N:ℤ)*(g.val 1 0 / N) := (Int.mul_ediv_cancel' cd).symm
       _ = 3*(N:ℤ)*k := by rw [hk]; ring

private theorem realize_coordinates {N : ℕ} (pos : 0 < N) (three : 3 ∣ N)
    (g : Gamma0 N) :
    let x := (upperCharacter N g).toAdd
    let y := (lowerCharacter pos three g).toAdd
    coordinatePair pos three (translation N ^ x.val * lowerGenerator N ^ y.val) = coordinatePair pos three g := by
  intro x y
  rw [map_mul,map_pow,map_pow,coordinatePair_T,coordinatePair_L]
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    change (Multiplicative.ofAdd (1:ZMod 3)^x.val * (1:Exponents)^y.val).toAdd = x
    simp [nsmul_eq_mul]
  · apply Multiplicative.toAdd.injective
    change ((1:Exponents)^x.val * Multiplicative.ofAdd (1:ZMod 3)^y.val).toAdd = y
    simp [nsmul_eq_mul]

/-- At every positive level divisible by three, the values on T and Λ_N
and the two explicit matrix coordinates give the value on every element. -/
theorem ramified_character_formula {N m : ℕ} (pos : 0 < N) (three : 3 ∣ N) (hm : 0 < m)
    (χ : Gamma0 N →* MuThree) (period : CongruenceAt m χ) (odd : χ.comp (reflectGammaZero N) = χ⁻¹)
    (g : Gamma0 N) :
    χ g = χ (translation N) ^ (upperCharacter N g).toAdd.val *
      χ (lowerGenerator N) ^ (lowerCharacter pos three g).toAdd.val := by
  let h := translation N ^ (upperCharacter N g).toAdd.val * lowerGenerator N ^ (lowerCharacter pos three g).toAdd.val
  have matchCoords : coordinatePair pos three h = coordinatePair pos three g := realize_coordinates pos three g
  have killed : coordinatePair pos three (g*h⁻¹) = 1 := by rw [map_mul,map_inv,matchCoords,mul_inv_cancel]
  obtain ⟨ub,lc⟩ := off_diagonal_of_coordinates pos three _ killed
  have result := trivial_of_off_diagonal hm χ period odd _ ub lc
  rw [map_mul,map_inv,mul_inv_eq_one] at result
  simpa only [h,map_mul,map_pow] using result

end OggCES.J0.CubicCharacter
