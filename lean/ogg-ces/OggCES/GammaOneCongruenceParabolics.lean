import OggCES.CubicCongruenceElimination

/-! # Two parabolics generate the image of Γ₁(N) in every congruence quotient -/

namespace OggCES.J1
open Matrix ModularGroup CongruenceSubgroup OggCES.J0.CubicCharacter
open scoped MatrixGroups

private abbrev lowerShear (N : ℕ) (l : ℤ) : SL(2,ℤ) :=
  (lowerUnipotent N (Multiplicative.ofAdd l)).val

private theorem lowerShear_mem {N : ℕ} {H : Subgroup SL(2,ℤ)}
    (h : (lowerGenerator N).val ∈ H) (l : ℤ) : lowerShear N l ∈ H := by
  have e : lowerUnipotent N (Multiplicative.ofAdd l) = lowerGenerator N ^ l := by
    rw [lowerGenerator, ← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp
  change (lowerUnipotent N (Multiplicative.ofAdd l)).val ∈ H
  rw [e]
  exact H.zpow_mem h l

private theorem lowerShear_entries (N : ℕ) (l : ℤ) : (lowerShear N l).val = !![1,0;(N:ℤ)*l,1] := rfl

private theorem shear_entries (N : ℕ) (g : SL(2,ℤ)) (l r : ℤ) :
    let z := lowerShear N l * g * T^r
    z 0 0 = g 0 0 ∧ z 0 1 = g 0 1 + g 0 0*r ∧ z 1 0 = g 1 0 + (N:ℤ)*l*g 0 0 := by
  change ((!![1,0;(N:ℤ)*l,1]*g.val)*(T^r).val) 0 0 = _ ∧
    ((!![1,0;(N:ℤ)*l,1]*g.val)*(T^r).val) 0 1 = _ ∧
    ((!![1,0;(N:ℤ)*l,1]*g.val)*(T^r).val) 1 0 = _
  rw [coe_T_zpow]
  simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,add_comm]

private theorem mem_of_reduce_eq {m : ℕ} {H : Subgroup SL(2,ℤ)} (level : Gamma m ≤ H)
    {z x : SL(2,ℤ)} (hz : z ∈ H)
    (e : SpecialLinearGroup.map (Int.castRingHom (ZMod m)) z =
      SpecialLinearGroup.map (Int.castRingHom (ZMod m)) x) : x ∈ H := by
  have diff : z⁻¹*x ∈ Gamma m := Gamma_mem'.mpr (by

    rw [map_mul,map_inv,e,inv_mul_cancel])
  simpa using H.mul_mem hz (level diff)

/-- Every subgroup with a positive principal period containing the translations at
infinity and zero of widths one and N contains the whole of Γ₁(N). -/
theorem gammaOne_le_of_congruence_parabolics {N m : ℕ} (hm : 0 < m)
    (H : Subgroup SL(2,ℤ)) (level : Gamma m ≤ H) (upper : T ∈ H)
    (lower : (lowerGenerator N).val ∈ H) : Gamma1 N ≤ H := by
  intro g hg
  have cop : IsCoprime (g 0 0) (g 1 0) := by
    refine ⟨g 1 1, -(g 0 1), ?_⟩
    linear_combination (det_fin_two g.val).symm.trans g.property
  obtain ⟨j,unit⟩ := unit_pivot m hm _ _ cop
  let x := T^j*g
  have xa : x 0 0 = g 0 0+j*g 1 0 := by
    change ((T^j).val*g.val) 0 0 = _
    rw [coe_T_zpow]
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  rw [← xa] at unit
  obtain ⟨v,hv⟩ := ZMod.intCast_surjective (↑unit.unit⁻¹ : ZMod m)
  have inv : (x 0 0 : ZMod m)*(v : ZMod m) = 1 := by rw [hv]; exact unit.unit.val_inv
  have hT : T ∈ Gamma1 N := by rw [Gamma1_mem]; simp [T]
  obtain ⟨a,_,c⟩ := (Gamma1_mem N x).mp ((Gamma1 N).mul_mem ((Gamma1 N).zpow_mem hT j) hg)
  obtain ⟨k,ak⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x 0 0-1) N).mp (by simp [a])
  obtain ⟨b,cb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x 1 0) N).mp c
  let y := T^k * lowerShear N 1
  have entries : y 0 0 = x 0 0 ∧ y 0 1 = k ∧ y 1 0 = N := by
    change ((T^k).val*(lowerShear N 1).val) 0 0 = _ ∧
      ((T^k).val*(lowerShear N 1).val) 0 1 = _ ∧ ((T^k).val*(lowerShear N 1).val) 1 0 = _
    rw [coe_T_zpow,lowerShear_entries]
    simp [Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination -ak
  let l := (b-1)*v
  let r := (x 0 1-k)*v
  let z := lowerShear N l*y*T^r
  obtain ⟨za,zb,zc⟩ := shear_entries N y l r
  have aa : (z 0 0 : ZMod m) = x 0 0 := congrArg (Int.cast (R:=ZMod m)) (za.trans entries.1)
  have bb : (z 0 1 : ZMod m) = x 0 1 := by
    rw [show z 0 1 = _ from zb,entries.1,entries.2.1]
    dsimp only [r]
    push_cast
    linear_combination ((x 0 1 : ZMod m)-k)*inv
  have cc : (z 1 0 : ZMod m) = x 1 0 := by
    rw [show z 1 0 = _ from zc,entries.1,entries.2.2,cb]
    dsimp only [l]
    push_cast
    linear_combination (N : ZMod m)*((b : ZMod m)-1)*inv
  have det (k : SL(2,ℤ)) : (k 0 0 : ZMod m)*k 1 1-k 0 1*k 1 0 = 1 := by
    simpa using congrArg (Int.castRingHom (ZMod m)) ((det_fin_two k.val).symm.trans k.property)
  have dz := det z
  rw [aa,bb,cc] at dz
  have dd : (z 1 1 : ZMod m) = x 1 1 := by
    linear_combination (v : ZMod m)*(dz-det x) - ((z 1 1 : ZMod m)-x 1 1)*inv
  have hz : z ∈ H := H.mul_mem (H.mul_mem (lowerShear_mem lower l)
    (H.mul_mem (H.zpow_mem upper k) (lowerShear_mem lower 1))) (H.zpow_mem upper r)
  apply (H.mul_mem_cancel_left (H.zpow_mem upper j)).mp
  apply mem_of_reduce_eq level hz (x := x)
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact aa | exact bb | exact cc | exact dd

end OggCES.J1

