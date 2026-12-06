import OggCES.CubicDiagonalWitness

/-! # Finite congruence characters of the divided group that kill its two unipotents -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Matrix ModularGroup CongruenceSubgroup CubicCharacter ReflectedFourier
open scoped MatrixGroups

private theorem lower_dvd {M : ℕ} (g : descentSubgroup M 3) : (M : ℤ) ∣ g.val 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property.1)

/-- The upper left entry modulo 3M is multiplicative on Γ₀(M) ∩ Γ⁰(3). -/
def diagonalResidue (M : ℕ) : descentSubgroup M 3 →* (ZMod (3*M))ˣ :=
  MonoidHom.toHomUnits {
    toFun := fun k : descentSubgroup M 3 ↦ ((k.val 0 0 : ℤ) : ZMod (3*M))
    map_one' := Int.cast_one
    map_mul' := by
      intro g h
      have off := Int.mul_dvd_mul ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp g.property.2)
        (lower_dvd h)
      have z : (((g.val 0 1 * h.val 1 0 : ℤ)) : ZMod (3*M)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using off)
      change ((((g.val.val*h.val.val) 0 0 : ℤ)) : ZMod (3*M)) = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, z, add_zero, Int.cast_mul] }

/-- Every unit residue occurs, even with the off-diagonal entries zero at that modulus. -/
theorem diagonalResidue_surjective {M : ℕ} (mp : 0 < M) : Function.Surjective (diagonalResidue M) := by
  intro v
  obtain ⟨g, ha, _, _, _⟩ := lift_diagonal_residue mp (by decide : 0 < 3)
    (Nat.mul_pos (by decide : 0 < 3) mp) v⁻¹
  exact ⟨g, Units.ext ((show (g.val 0 0 : ZMod (3*M)) = _ from ha).trans (by rw [inv_inv]))⟩

private def U (M : ℕ) (t : ℤ) : descentSubgroup M 3 :=
  ⟨(T^3)^t, (descentSubgroup M 3).zpow_mem (translation_cube_mem M) t⟩

private def L (M : ℕ) (t : ℤ) : descentSubgroup M 3 :=
  ⟨(lowerUnipotent M (Multiplicative.ofAdd t)).val,
    (lowerUnipotent M (Multiplicative.ofAdd t)).property, Int.cast_zero⟩

private theorem upper_entries (M : ℕ) (t : ℤ) : (U M t).val.val = !![1,3*t;0,1] := by
  change ((T^3)^t).val = _
  rw [← zpow_natCast T 3, ← _root_.zpow_mul, coe_T_zpow]
  rfl

private theorem lower_entries (M : ℕ) (t : ℤ) : (L M t).val.val = !![1,0;(M:ℤ)*t,1] := rfl

/-- Multiplying a character by its reflection kills the reflected-odd part. -/
def symmetricPart {M : ℕ} (χ : descentSubgroup M 3 →* MuThree) := χ * χ.comp (reflect M)

private theorem symmetric_upper {M : ℕ} (χ : descentSubgroup M 3 →* MuThree) (t : ℤ) :
    symmetricPart χ (U M t) = 1 := by
  have eqn : reflect M (U M t) = (U M t)⁻¹ := by
    apply Subtype.ext
    change conjugateMatrix ((T^3)^t) = ((T^3)^t)⁻¹
    rw [map_zpow, map_pow, reflected_translation, inv_pow, _root_.inv_zpow]
  change χ (U M t)*χ (reflect M (U M t)) = 1
  rw [eqn, map_inv, mul_inv_cancel]

private theorem symmetric_lower {M : ℕ} (χ : descentSubgroup M 3 →* MuThree) (t : ℤ) :
    symmetricPart χ (L M t) = 1 := by
  have eqn : reflect M (L M t) = (L M t)⁻¹ := by
    apply Subtype.ext
    change conjugateMatrix (lowerUnipotent M (Multiplicative.ofAdd t)).val =
      ((lowerUnipotent M (Multiplicative.ofAdd t))⁻¹).val
    rw [← map_inv]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · change -(0 : ℤ) = 0; exact neg_zero
    · change -((M : ℤ)*t) = (M : ℤ)*(-t); ring
    · rfl
  change χ (L M t)*χ (reflect M (L M t)) = 1
  rw [eqn, map_inv, mul_inv_cancel]

private theorem equal_at_modulus {M m : ℕ} {χ : descentSubgroup M 3 →* MuThree}
    (period : ∀ k : descentSubgroup M 3, k.val ∈ Gamma m → χ k = 1) {g h : descentSubgroup M 3}
    (same : ∀ i j, (g.val i j : ZMod m) = (h.val i j : ZMod m)) : χ g = χ h := by
  let π := (SpecialLinearGroup.map (Int.castRingHom (ZMod m))).comp (descentSubgroup M 3).subtype
  have eqn : π g = π h := by
    apply Matrix.SpecialLinearGroup.ext
    exact same
  have mem : (g*h⁻¹).val ∈ Gamma m := by
    apply Gamma_mem'.mpr
    change π (g*h⁻¹) = 1
    rw [map_mul, map_inv, eqn, mul_inv_cancel]
  have e := period (g*h⁻¹) mem
  rwa [map_mul, map_inv, mul_inv_eq_one] at e

private theorem symmetric_period {M m : ℕ} {χ : descentSubgroup M 3 →* MuThree}
    (period : ∀ k : descentSubgroup M 3, k.val ∈ Gamma m → χ k = 1) :
    ∀ k : descentSubgroup M 3, k.val ∈ Gamma m → symmetricPart χ k = 1 := by
  intro k hk
  have reflected : (reflect M k).val ∈ Gamma m := by
    obtain ⟨a,b,c,d⟩ := Gamma_mem.mp hk
    apply Gamma_mem.mpr
    refine ⟨a, ?_, ?_, d⟩
    · change ((-(k.val 0 1) : ℤ) : ZMod m) = 0
      rw [Int.cast_neg,b,neg_zero]
    · change ((-(k.val 1 0) : ℤ) : ZMod m) = 0
      rw [Int.cast_neg,c,neg_zero]
  change χ k * χ (reflect M k) = 1
  rw [period k hk, period _ reflected, mul_one]

private theorem entry_match {M m : ℕ} (χ : descentSubgroup M 3 →* MuThree)
    (period : ∀ k : descentSubgroup M 3, k.val ∈ Gamma m → χ k = 1)
    (g h : descentSubgroup M 3) (pivot : g.val 0 0 = h.val 0 0) (iv : ℤ)
    (cancel : (g.val 0 0 : ZMod m)*(iv : ZMod m) = 1) : symmetricPart χ g = symmetricPart χ h := by
  obtain ⟨b,gb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp g.property.2
  obtain ⟨B,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.property.2
  obtain ⟨c,gc⟩ := lower_dvd g
  obtain ⟨C,hc⟩ := lower_dvd h
  let l := (C-c)*iv
  let r := (B-b)*iv
  let z := L M l*g*U M r
  have e : z.val.val = (!![1,0;(M:ℤ)*l,1]*g.val.val)*!![1,3*r;0,1] := by
    change ((L M l).val.val*g.val.val)*(U M r).val.val = _
    rw [upper_entries, lower_entries]
  have za : z.val 0 0 = g.val 0 0 := by simp [e, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have zb : z.val 0 1 = g.val 0 0*(3*r)+g.val 0 1 := by simp [e, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have zc : z.val 1 0 = (M:ℤ)*l*g.val 0 0 + g.val 1 0 := by simp [e, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have aa : (z.val 0 0 : ZMod m) = h.val 0 0 := by rw [za,pivot]
  have bb : (z.val 0 1 : ZMod m) = h.val 0 1 := by
    rw [zb,gb,hb]
    dsimp only [r]
    push_cast
    linear_combination 3*((B : ZMod m)-b)*cancel
  have cc : (z.val 1 0 : ZMod m) = h.val 1 0 := by
    rw [zc,gc,hc]
    dsimp only [l]
    push_cast
    linear_combination (M : ZMod m)*((C : ZMod m)-c)*cancel
  have det (k : descentSubgroup M 3) : (k.val 0 0 : ZMod m)*k.val 1 1 - k.val 0 1*k.val 1 0 = 1 := by
    simpa using congrArg (Int.castRingHom (ZMod m)) ((det_fin_two k.val.val).symm.trans k.val.property)
  have dz := det z
  rw [aa,bb,cc] at dz
  have sameD : (z.val 1 1 : ZMod m) = h.val 1 1 := by
    rw [pivot] at cancel
    linear_combination (iv : ZMod m)*(dz-det h) - ((z.val 1 1 : ZMod m)-h.val 1 1)*cancel
  have eqn := equal_at_modulus (symmetric_period period) (g:=z) (h:=h) (by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact aa | exact bb | exact cc | exact sameD)
  simpa only [z, map_mul, symmetric_lower, symmetric_upper, one_mul, mul_one] using eqn

/-- The reflection-even part of any finite congruence cubic character is a
Dirichlet character on the units modulo 3M, evaluated on the upper left entry. -/
theorem symmetricPart_dirichlet {M m : ℕ} (mp : 0 < M) (hm : 0 < m) (χ : descentSubgroup M 3 →* MuThree)
    (period : ∀ k : descentSubgroup M 3, k.val ∈ Gamma m → χ k = 1) :
    ∃ ψ : (ZMod (3*M))ˣ →* MuThree, ψ.comp (diagonalResidue M) = symmetricPart χ := by
  let f := diagonalResidue M
  have kernel : f.ker ≤ (symmetricPart χ).ker := by
    intro g mem
    have n : (3:ℤ)*M ∣ g.val 0 0-1 := by
      have val := congrArg Units.val (MonoidHom.mem_ker.mp mem)
      change (g.val 0 0 : ZMod (3*M)) = 1 at val
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (g.val 0 0-1) (3*M)).mp (by simp [val])
    obtain ⟨k, ak⟩ := n
    obtain ⟨b, gb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp g.property.2
    obtain ⟨c, gc⟩ := lower_dvd g
    have cop : IsCoprime (g.val 0 0) (3*g.val 1 0) := by
      refine ⟨g.val 1 1, -b, ?_⟩
      have dt := (det_fin_two g.val.val).symm.trans g.val.property
      rw [gb] at dt
      linear_combination dt
    obtain ⟨j, uj⟩ := unit_pivot m hm _ _ cop
    let x := U M j*g
    have xa : x.val 0 0 = g.val 0 0+3*j*g.val 1 0 := by
      change ((U M j).val.val*g.val.val) 0 0 = _
      rw [upper_entries]
      simp [Matrix.mul_apply,Fin.sum_univ_two]
    have ux : IsUnit (x.val 0 0 : ZMod m) := by
      rw [xa, show 3*j*g.val 1 0 = j*(3*g.val 1 0) by ring]
      exact uj
    obtain ⟨iv,hv⟩ := ZMod.intCast_surjective (↑ux.unit⁻¹ : ZMod m)
    have cancel : (x.val 0 0 : ZMod m)*(iv : ZMod m) = 1 := by rw [hv]; exact ux.unit.val_inv
    let y := U M (k+j*c)*L M 1
    have ya : x.val 0 0 = y.val 0 0 := by
      change x.val 0 0 = ((U M (k+j*c)).val.val*(L M 1).val.val) 0 0
      rw [upper_entries,lower_entries,xa,gc]
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_one]
      linear_combination ak
    have eqn := entry_match χ period x y ya iv cancel
    simpa only [MonoidHom.mem_ker, x, y, map_mul, symmetric_upper, symmetric_lower, one_mul, mul_one] using eqn
  let onto := diagonalResidue_surjective mp
  exact ⟨(f.liftOfRightInverse _ (Function.surjInv_eq onto)) ⟨_,kernel⟩,
    f.liftOfRightInverse_comp _ (Function.surjInv_eq onto) ⟨_,kernel⟩⟩

end OggCES.J0.CubicDescent

