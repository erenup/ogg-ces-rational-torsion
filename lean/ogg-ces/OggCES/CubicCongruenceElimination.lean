import OggCES.CubicCharacterReflection
import OggCES.CubicKernelBasis
import Mathlib.Data.ZMod.Units

/-! # Cubic characters at a composite principal level

For a matrix with b divisible by 3 and c divisible by 3N, row and
column operations of cubic exponent reduce it to a diagonal matrix
modulo any chosen positive modulus. Reflection fixes that diagonal.
This simultaneously eliminates the components away from three. -/

namespace OggCES.J0.CubicCharacter

open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

/-- Reduction of Γ₀(N) modulo a principal level. -/
def reduceOn (N m : ℕ) : Gamma0 N →* SL(2, ZMod m) :=
  (SpecialLinearGroup.map (Int.castRingHom (ZMod m))).comp (Gamma0 N).subtype

def CongruenceAt {N : ℕ} {A : Type*} [Group A] (m : ℕ) (χ : Gamma0 N →* A) : Prop :=
  ∀ g : Gamma0 N, g.val ∈ Gamma m → χ g = 1

theorem CongruenceAt.eq_of_reduce_eq {N m : ℕ} {A : Type*} [Group A] {χ : Gamma0 N →* A}
    (period : CongruenceAt m χ) {g h : Gamma0 N} (eqn : reduceOn N m g = reduceOn N m h) :
    χ g = χ h := by
  have mem : (g*h⁻¹).val ∈ Gamma m := by
    apply Gamma_mem'.mpr
    change reduceOn N m (g*h⁻¹) = 1
    rw [map_mul, map_inv, eqn, mul_inv_cancel]
  have e := period (g*h⁻¹) mem
  rwa [map_mul, map_inv, mul_inv_eq_one] at e

/-- An integral row operation on a primitive column can make its pivot a unit
modulo any prescribed positive modulus. -/
theorem unit_pivot (m : ℕ) (hm : 0 < m) (a c : ℤ) (cop : IsCoprime a c) :
    ∃ t : ℤ, IsUnit (((a+t*c : ℤ) : ZMod m)) := by
  by_cases zero : c = 0
  · subst c
    refine ⟨0, ?_⟩
    simpa using (isCoprime_zero_right.mp cop).map (Int.castRingHom (ZMod m))
  let n := c.natAbs * m
  let _ : NeZero n := ⟨(Nat.mul_pos (Int.natAbs_pos.mpr zero) hm).ne'⟩
  have cd : c.natAbs ∣ n := dvd_mul_right _ _
  have md : m ∣ n := dvd_mul_left _ _
  have cz : (c : ZMod c.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.ofNat_dvd_left.mpr dvd_rfl)
  have ac := cop.map (Int.castRingHom (ZMod c.natAbs))
  change IsCoprime (a : ZMod c.natAbs) (c : ZMod c.natAbs) at ac
  rw [cz, isCoprime_zero_right] at ac
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective cd ac.unit
  let u : ℤ := v.val.val
  have residue {d : ℕ} (div : d ∣ n) : (u : ZMod d) = (ZMod.unitsMap div v).val := by
    change ((↑(v.val.val : ℕ) : ℤ) : ZMod d) = ZMod.castHom div (ZMod d) v.val
    rw [← ZMod.natCast_zmod_val v.val, map_natCast]
    simp
  have ua : (u : ZMod c.natAbs) = a := (residue cd).trans ((congrArg Units.val hv).trans ac.unit_spec)
  have dvd : c ∣ u-a := by
    have diff := (ZMod.intCast_zmod_eq_zero_iff_dvd (u-a) c.natAbs).mp (by simp [ua])
    exact (show c ∣ (c.natAbs : ℤ) by rw [← Int.natAbs_dvd_natAbs]; simp).trans diff
  obtain ⟨t, ht⟩ := dvd
  refine ⟨t, ?_⟩
  rw [show a+t*c=u by linear_combination -ht, residue md]
  exact (ZMod.unitsMap md v).isUnit

theorem muThree_pow (u : MuThree) : u^3 = 1 := Subtype.ext u.property

private theorem character_upper_cube {N : ℕ} (χ : Gamma0 N →* MuThree) (t : ℤ) :
    χ (translation N ^ (3*t)) = 1 := by
  rw [map_zpow, _root_.zpow_mul]
  change ((χ (translation N))^(3:ℕ))^t = 1
  rw [muThree_pow, _root_.one_zpow]

private theorem character_lower_cube {N : ℕ} (χ : Gamma0 N →* MuThree) (t : ℤ) :
    χ (lowerUnipotent N (Multiplicative.ofAdd (3*t))) = 1 := by
  have e : Multiplicative.ofAdd (3*t) = Multiplicative.ofAdd t ^ (3:ℕ) := by
    apply Multiplicative.toAdd.injective
    simp
  rw [e, map_pow, map_pow, muThree_pow]

private theorem diagonal_value {N m : ℕ} {χ : Gamma0 N →* MuThree}
    (period : CongruenceAt m χ) (odd : χ.comp (reflectGammaZero N) = χ⁻¹)
    (g : Gamma0 N) (b : (g.val 0 1 : ZMod m) = 0) (c : (g.val 1 0 : ZMod m) = 0) : χ g = 1 := by
  have same : reduceOn N m (reflectGammaZero N g) = reduceOn N m g := by
    ext i j
    change (((ReflectedFourier.conjugateMatrix g.val) i j : ℤ) : ZMod m) = (g.val i j : ZMod m)
    fin_cases i <;> fin_cases j
    · rfl
    · change ((-(g.val 0 1) : ℤ) : ZMod m) = (g.val 0 1 : ZMod m)
      rw [Int.cast_neg,b,neg_zero]
    · change ((-(g.val 1 0) : ℤ) : ZMod m) = (g.val 1 0 : ZMod m)
      rw [Int.cast_neg,c,neg_zero]
    · rfl
  have inverse : χ g = (χ g)⁻¹ := (period.eq_of_reduce_eq same).symm.trans (DFunLike.congr_fun odd g)
  have sq : χ g * χ g = 1 := (congrArg (· * χ g) inverse).trans (inv_mul_cancel _)
  have cube : χ g * χ g * χ g = 1 := by simpa [pow_succ] using muThree_pow (χ g)
  rwa [sq, one_mul] at cube

private theorem shear_entries {N : ℕ} (g : Gamma0 N) (l r : ℤ) :
    let z := lowerUnipotent N (Multiplicative.ofAdd l) * g * translation N ^ r
    z.val 0 1 = g.val 0 1 + g.val 0 0*r ∧ z.val 1 0 = g.val 1 0 + (N:ℤ)*l*g.val 0 0 := by
  change ((!![1,0;(N:ℤ)*l,1]*g.val.val)*(T^r).val) 0 1 = _ ∧
    ((!![1,0;(N:ℤ)*l,1]*g.val.val)*(T^r).val) 1 0 = _
  rw [coe_T_zpow]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, add_comm]

/-- An anti-invariant cubic congruence character kills every matrix
with b divisible by 3 and c divisible by 3N. -/
theorem trivial_of_off_diagonal {N m : ℕ} (hm : 0 < m) (χ : Gamma0 N →* MuThree)
    (period : CongruenceAt m χ) (odd : χ.comp (reflectGammaZero N) = χ⁻¹) (g : Gamma0 N)
    (upper : (3:ℤ) ∣ g.val 0 1) (lower : (3:ℤ)*N ∣ g.val 1 0) : χ g = 1 := by
  obtain ⟨b, hb⟩ := upper
  obtain ⟨c, hc⟩ := lower
  have cop : IsCoprime (g.val 0 0) (3*g.val 1 0) := by
    refine ⟨g.val 1 1, -b, ?_⟩
    have determinant := (det_fin_two g.val.val).symm.trans g.val.property
    rw [hb] at determinant
    linear_combination (norm := ring) determinant
  obtain ⟨k, pivot⟩ := unit_pivot m hm _ _ cop
  let h := translation N ^ (3*k) * g
  have ha : h.val 0 0 = g.val 0 0 + k*(3*g.val 1 0) := by
    change ((T^(3*k)).val * g.val.val) 0 0 = _
    rw [coe_T_zpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hb' : h.val 0 1 = 3*(b+k*g.val 1 1) := by
    change ((T^(3*k)).val * g.val.val) 0 1 = _
    rw [coe_T_zpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
    ring
  have hc' : h.val 1 0 = 3*(N:ℤ)*c := by
    change ((T^(3*k)).val * g.val.val) 1 0 = _
    rw [coe_T_zpow]
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hc
  rw [← ha] at pivot
  obtain ⟨v, hv⟩ := ZMod.intCast_surjective (↑pivot.unit⁻¹ : ZMod m)
  have cancel : (h.val 0 0 : ZMod m) * (v : ZMod m) = 1 := by
    rw [hv]
    exact pivot.unit.val_inv
  let b' := b+k*g.val 1 1
  let l := -c*v
  let r := -b'*v
  let z := lowerUnipotent N (Multiplicative.ofAdd (3*l)) * h * translation N ^ (3*r)
  have entries := shear_entries h (3*l) (3*r)
  have bz : (z.val 0 1 : ZMod m) = 0 := by
    rw [show z.val 0 1 = _ from entries.1, hb']
    change (((3*b' + h.val 0 0*(3*(-b'*v)) : ℤ) : ZMod m)) = 0
    push_cast
    linear_combination (norm := ring) -3*(b':ZMod m)*cancel
  have cz : (z.val 1 0 : ZMod m) = 0 := by
    rw [show z.val 1 0 = _ from entries.2, hc']
    change (((3*(N:ℤ)*c + N*(3*(-c*v))*h.val 0 0 : ℤ) : ZMod m)) = 0
    push_cast
    linear_combination (norm := ring) -3*(N:ZMod m)*(c:ZMod m)*cancel
  have hz := diagonal_value period odd z bz cz
  simpa only [z, h, map_mul, character_upper_cube, character_lower_cube, mul_one, one_mul] using hz

end OggCES.J0.CubicCharacter
