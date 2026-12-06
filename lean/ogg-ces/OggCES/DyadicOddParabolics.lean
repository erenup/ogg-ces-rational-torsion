import OggCES.DyadicCharacterUniversality
import OggCES.CubicCongruenceElimination
import Mathlib.Data.Nat.Factorization.Basic

/-! # Equality of the two quadratic unipotent values at odd level -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

/-- An odd power clears the odd part of a period. The resulting upper and
lower transvections are conjugate up to inversion modulo that period. -/
private theorem compare_unipotents {N m : ℕ} (odd : Odd N) (mp : 0<m) :
    ∃ (b : ℕ) (g : Gamma0 N), Odd b ∧
      reduceOn N m (g * translation N ^ (N*b)) =
        reduceOn N m (lowerUnipotent N (Multiplicative.ofAdd (-(b:ℤ))) * g) := by
  obtain ⟨e,b,ob,hm⟩ := Nat.exists_eq_two_pow_mul_odd mp.ne'
  have cop : IsCoprime (N:ℤ) ((2:ℕ)^e:ℕ) := Nat.isCoprime_iff_coprime.mpr (odd.coprime_two_right.pow_right e)
  obtain ⟨v,k,bez⟩ := cop
  let w : ℤ := N*v
  have dv : (m:ℤ) ∣ (b:ℤ)*(w-1) := by
    refine ⟨-k,?_⟩
    rw [hm]
    dsimp only [w]
    push_cast at bez ⊢
    linear_combination (b:ℤ)*bez
  have ann : (b:ZMod m)*((w:ZMod m)-1)=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
  let D : SL(2,ℤ) := ⟨!![1-w,w-2;w,1-w],by rw [det_fin_two_of]; ring⟩
  have mem : D ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    change ((N*v:ℤ):ZMod N) = 0
    simp
  let g : Gamma0 N := ⟨D,mem⟩
  refine ⟨b,g,ob,?_⟩
  have trans : ((translation N ^ (N*b)).val).val = !![1,((N*b:ℕ):ℤ);0,1] := by
    change (T^(N*b)).val=_
    rw [← zpow_natCast,coe_T_zpow]
  have low : (lowerUnipotent N (Multiplicative.ofAdd (-(b:ℤ)))).val.val = !![1,0;(N:ℤ)*(-b),1] := rfl
  ext i j
  change ((((D.val*((translation N ^ (N*b)).val).val) i j):ℤ):ZMod m) =
    (((((lowerUnipotent N (Multiplicative.ofAdd (-(b:ℤ)))).val.val*D.val) i j):ℤ):ZMod m)
  rw [trans,low]
  fin_cases i <;> fin_cases j <;> simp [D,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | linear_combination -(N:ZMod m)*ann | linear_combination 2*(N:ZMod m)*ann

/-- The two elementary parabolic generators have the same value for every
quadratic congruence character at an odd (possibly composite) level. -/
theorem quadratic_parabolic_values {N m : ℕ} {C : Type*} [CommGroup C] (odd : Odd N) (mp : 0<m)
    (χ : Gamma0 N →* C) (period : CongruenceAt m χ) (square : ∀ g, (χ g)^2=1) :
    χ (translation N) = χ (lowerGenerator N) := by
  obtain ⟨b,g,ob,eqn⟩ := compare_unipotents odd mp
  have mul := period.eq_of_reduce_eq eqn
  have low : lowerUnipotent N (Multiplicative.ofAdd (-(b:ℤ))) = (lowerGenerator N ^ b)⁻¹ := by
    rw [lowerGenerator,← map_pow,← map_inv]
    congr 1
    apply Multiplicative.toAdd.injective
    simp
  rw [low,map_mul,map_mul,map_inv,map_pow,map_pow] at mul
  have pow (z : Gamma0 N) {n : ℕ} (on : Odd n) : (χ z)^n=χ z := by
    obtain ⟨t,ht⟩ := on
    rw [ht,pow_succ,pow_mul,square,one_pow,one_mul]
  have eq' : χ (translation N) = (χ (lowerGenerator N))⁻¹ := by
    rw [pow _ (odd.mul ob),pow _ ob] at mul
    exact mul_left_cancel (mul.trans (mul_comm _ _))
  have inv : (χ (lowerGenerator N))⁻¹=χ (lowerGenerator N) :=
    inv_eq_of_mul_eq_one_left (by simpa [pow_two] using square (lowerGenerator N))
  exact eq'.trans inv

end OggCES.J0.DyadicCharacter

