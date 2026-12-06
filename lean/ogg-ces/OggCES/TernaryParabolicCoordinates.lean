import OggCES.ModularCubicCharacter

/-! # Cubic coordinates at levels divisible by three

On Γ₀(M) the upper and the divided lower entry give two cubic
characters. Their values factor through principal level 3M. -/

namespace OggCES.J0.CubicCharacter

open Matrix CongruenceSubgroup
open scoped MatrixGroups

private theorem lower_dvd {M : ℕ} (g : Gamma0 M) : (M : ℤ) ∣ g.val 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property)

private theorem lower_zero {M : ℕ} (hM : 3 ∣ M) (g : Gamma0 M) :
    (g.val 1 0 : ZMod 3) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  exact (show (3:ℤ) ∣ (M:ℤ) by exact_mod_cast hM).trans (lower_dvd g)

private theorem diagonal {M : ℕ} (hM : 3 ∣ M) (g : Gamma0 M) :
    (g.val 1 1 : ZMod 3) * g.val 0 0 = 1 ∧
    (g.val 0 0 : ZMod 3) * g.val 0 0 = 1 := by
  have det : (g.val 0 0 : ZMod 3) * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    simpa using congrArg (Int.cast (R := ZMod 3)) ((det_fin_two g.val.val).symm.trans g.val.property)
  rw [lower_zero hM g, mul_zero, sub_zero] at det
  exact (by decide : ∀ a d : ZMod 3, a*d=1 → d*a=1 ∧ a*a=1) _ _ det

/-- The exponent b/d is b*d over the field of three elements. -/
def upperCharacter (M : ℕ) : Gamma0 M →* Exponents :=
  modularCharacter.comp (Gamma0 M).subtype

theorem upperCharacter_apply {M : ℕ} (hM : 3 ∣ M) (g : Gamma0 M) :
    (upperCharacter M g).toAdd = (g.val 0 1 : ZMod 3) * g.val 1 1 := by
  change (modularCharacter g.val).toAdd = _
  rw [modularCharacter_apply, if_pos (lower_zero hM g)]

private def lowerQuot {M : ℕ} (g : Gamma0 M) : ℤ := g.val 1 0 / (M : ℤ)

private theorem mul_lowerQuot {M : ℕ} (g : Gamma0 M) :
    (M : ℤ) * lowerQuot g = g.val 1 0 := Int.mul_ediv_cancel' (lower_dvd g)

private theorem lowerQuot_mul {M : ℕ} (pos : 0 < M) (g h : Gamma0 M) :
    lowerQuot (g*h) = lowerQuot g * h.val 0 0 + g.val 1 1 * lowerQuot h := by
  apply mul_left_cancel₀ (show (M : ℤ) ≠ 0 by exact_mod_cast pos.ne')
  rw [mul_lowerQuot]
  change (g.val.val*h.val.val) 1 0 = _
  rw [(Matrix.two_mul_expl ..).2.2.1]
  linear_combination (norm := ring) -(h.val 0 0) * mul_lowerQuot g - (g.val 1 1) * mul_lowerQuot h

/-- The exponent (c/M)/a is (c/M)*a over the field of three elements. -/
def lowerCharacter {M : ℕ} (pos : 0 < M) (hM : 3 ∣ M) : Gamma0 M →* Exponents where
  toFun g := Multiplicative.ofAdd ((lowerQuot g : ZMod 3) * g.val 0 0)
  map_one' := by
    change (((0 : ℤ) / (M : ℤ) : ℤ) : ZMod 3) * _ = 0
    simp
  map_mul' g h := by
    change (lowerQuot (g*h) : ZMod 3) * (((g.val.val*h.val.val) 0 0 : ℤ) : ZMod 3) =
      (lowerQuot g : ZMod 3) * g.val 0 0 + (lowerQuot h : ZMod 3) * h.val 0 0
    rw [lowerQuot_mul pos, (Matrix.two_mul_expl ..).1]
    push_cast
    rw [lower_zero hM h, mul_zero, add_zero]
    linear_combination (norm := ring)
      (lowerQuot g : ZMod 3) * (g.val 0 0 : ZMod 3) * (diagonal hM h).2 +
      (lowerQuot h : ZMod 3) * (h.val 0 0 : ZMod 3) * (diagonal hM g).1

theorem lowerCharacter_apply {M : ℕ} (pos : 0 < M) (hM : 3 ∣ M) (g : Gamma0 M) :
    (lowerCharacter pos hM g).toAdd =
      (((g.val 1 0 / (M:ℤ)) : ℤ) : ZMod 3) * g.val 0 0 := rfl

/-- Principal level 3M annihilates both coordinates, including when
the power of three in M is arbitrarily large. -/
theorem principal_coordinates {M : ℕ} (pos : 0 < M) (hM : 3 ∣ M) (g : Gamma0 M)
    (mem : g.val ∈ Gamma (3*M)) :
    upperCharacter M g = 1 ∧ lowerCharacter pos hM g = 1 := by
  obtain ⟨_, b, c, _⟩ := Gamma_mem.mp mem
  have dvd_b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp b
  have dvd_c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp c
  push_cast at dvd_b dvd_c
  have b3 : (g.val 0 1 : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((dvd_mul_right (3 : ℤ) M).trans dvd_b)
  obtain ⟨k, hk⟩ := dvd_c
  have eqn : g.val 1 0 / (M : ℤ) = 3*k := by
    rw [hk, show (3:ℤ)*M*k = (3*k)*M by ring]
    exact Int.mul_ediv_cancel _ (by exact_mod_cast pos.ne')
  constructor
  · apply Multiplicative.toAdd.injective
    rw [upperCharacter_apply hM, b3, zero_mul, toAdd_one]
  · apply Multiplicative.toAdd.injective
    rw [lowerCharacter_apply, eqn, Int.cast_mul, toAdd_one]
    change (0 : ZMod 3) * _ * _ = 0
    simp

end OggCES.J0.CubicCharacter
