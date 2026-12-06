import OggCES.GammaZeroTwoGenerators

/-! # The octic congruence character of Γ₀(2) -/

namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CubicCharacter CongruenceSubgroup
open scoped MatrixGroups

private def numerator (a b c : ℤ) : ℤ := a^2 + 2*a*b + a*c - 1

/-- This exponent takes T to 1 and R₂ to 0. The numerator modulo sixteen
determines its half modulo eight. -/
def octicExponent (g : Gamma0 2) : ZMod 8 :=
  ((numerator (g.val 0 0) (g.val 0 1) (g.val 1 0) / 2 : ℤ) : ZMod 8)

theorem octic_one : octicExponent 1 = 0 := by decide
theorem octic_translation : octicExponent (translation 2) = 1 := by decide
theorem octic_lower : octicExponent (lowerGenerator 2) = 1 := by decide
theorem octic_elliptic : octicExponent ellipticTwo = 0 := by decide

private theorem increment {A B k : ℤ} (h : A = B + 2 + 16*k) :
    ((A / 2 : ℤ) : ZMod 8) = ((B / 2 : ℤ) : ZMod 8) + 1 := by
  rw [← Int.cast_one (R := ZMod 8), ← Int.cast_add, ZMod.intCast_eq_intCast_iff']
  omega

private theorem first_square {a b c d : ℤ} (det : a*d - b*c = 1) (even : (2:ℤ) ∣ c) :
    (8:ℤ) ∣ a^2-1 := by
  obtain ⟨s, rfl⟩ := even
  have ad : (a : ZMod 2) * (d : ZMod 2) = 1 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
      show (2 : ZMod 2) = 0 by decide, zero_mul, mul_zero, sub_zero] using congrArg (Int.cast (R := ZMod 2)) det
  have one := (by decide : ∀ i j : ZMod 2, i*j = 1 → i = 1) _ _ ad
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-1) 2).mp (by push_cast; rw [one, sub_self])
  obtain ⟨t, ht⟩ := Int.two_dvd_mul_add_one k
  refine ⟨t, ?_⟩
  rw [show a = 2*k+1 by omega]
  linear_combination 4*ht

private theorem lower_congruence : ∀ a b s d : ZMod 4,
    a*d - b*(2*s) = 1 → b*(a + 2*s + d + 2*b) = 0 := by decide

private theorem lower_increment {a b c d : ℤ} (det : a*d-b*c=1) (even : (2:ℤ) ∣ c) :
    ∃ k : ℤ, numerator (a+2*b) b (c+2*d) = numerator a b c + 2 + 16*k := by
  obtain ⟨s, rfl⟩ := even
  have red : (a : ZMod 4)*d - b*(2*s) = 1 := by exact_mod_cast congrArg (Int.cast (R := ZMod 4)) det
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd (b*(a+2*s+d+2*b)) 4).mp (by
    push_cast
    exact lower_congruence _ _ _ _ red)
  obtain ⟨k, hk⟩ := div
  refine ⟨k, ?_⟩
  dsimp [numerator]
  linear_combination 2*det + 4*hk

private theorem right_steps (g : Gamma0 2) :
    octicExponent (g*translation 2) = octicExponent g + 1 ∧
    octicExponent (g*lowerGenerator 2) = octicExponent g + 1 := by
  have det := (det_fin_two g.val.val).symm.trans g.val.property
  have even := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (Gamma0_mem.mp g.property)
  obtain ⟨k, hk⟩ := first_square det even
  obtain ⟨j, hj⟩ := lower_increment det even
  constructor
  · apply increment (k := k)
    change numerator ((g.val.val * (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ)) 0 0) ((g.val.val * (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ)) 0 1)
      ((g.val.val * (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ)) 1 0) = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, numerator]
    linear_combination 2*hk
  · apply increment (k := j)
    change numerator ((g.val.val * (!![1,0;2,1] : Matrix (Fin 2) (Fin 2) ℤ)) 0 0) ((g.val.val * (!![1,0;2,1] : Matrix (Fin 2) (Fin 2) ℤ)) 0 1)
      ((g.val.val * (!![1,0;2,1] : Matrix (Fin 2) (Fin 2) ℤ)) 1 0) = _
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm, mul_left_comm] using hj

theorem octic_mul (g h : Gamma0 2) : octicExponent (g*h) = octicExponent g + octicExponent h := by
  let K : Subgroup (Gamma0 2) := {
    carrier := {h | ∀ x, octicExponent (x*h) = octicExponent x + octicExponent h}
    one_mem' := fun x ↦ by simp [octic_one]
    mul_mem' := fun {a b} (ha : ∀ x, octicExponent (x*a) = _) (hb : ∀ x, octicExponent (x*b) = _) x ↦
      by rw [← mul_assoc, hb, ha, hb, add_assoc]
    inv_mem' := fun {a} (ha : ∀ x, octicExponent (x*a) = _) x ↦ by
      have left := ha (x*a⁻¹)
      have right := ha a⁻¹
      rw [inv_mul_cancel, octic_one] at right
      rw [inv_mul_cancel_right] at left
      linear_combination -left + right }
  have tk : translation 2 ∈ K := fun x ↦ by rw [octic_translation]; exact (right_steps x).1
  have lk : lowerGenerator 2 ∈ K := fun x ↦ by rw [octic_lower]; exact (right_steps x).2
  have total : (⊤ : Subgroup (Gamma0 2)) ≤ K := by
    rw [← gammaZeroTwo_generators, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact tk
    · exact K.mul_mem lk (K.inv_mem tk)
  exact (show ∀ x, octicExponent (x*h) = _ from total (Subgroup.mem_top h)) g

def octicCharacter : Gamma0 2 →* Multiplicative (ZMod 8) where
  toFun g := Multiplicative.ofAdd (octicExponent g)
  map_one' := congrArg Multiplicative.ofAdd octic_one
  map_mul' g h := congrArg Multiplicative.ofAdd (octic_mul g h)

/-- Dependence only on the reduction of the matrix modulo 16. -/
theorem octic_residue {g h : Gamma0 2}
    (eqn : ∀ i j, (g.val i j : ZMod 16) = (h.val i j : ZMod 16)) : octicExponent g = octicExponent h := by
  have same : (numerator (g.val 0 0) (g.val 0 1) (g.val 1 0) : ZMod 16) =
      (numerator (h.val 0 0) (h.val 0 1) (h.val 1 0) : ZMod 16) := by simp only [numerator, Int.cast_sub,
        Int.cast_add, Int.cast_pow, Int.cast_mul, eqn]
  have mod16 := (ZMod.intCast_eq_intCast_iff' _ _ 16).mp same
  unfold octicExponent
  rw [ZMod.intCast_eq_intCast_iff']
  omega

end OggCES.J0.DyadicCharacter

