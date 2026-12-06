import OggCES.QuadraticCharacterRealization

/-! # Descent from realizing units for even quadratic Dirichlet characters -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier FourierDivisor CubicCharacter PadicDisc

/-- If the even quadratic characters of an odd level have realizing units,
a rational function that becomes a square in the congruence tower is a
rational constant times a unit of zero binary pattern, a power of j−1728
of exponent at most one, and a rational square. -/
theorem quadratic_kernel_of_character_units {N : ℕ} (np : 0 < N) (odd : Odd N)
    (realize : ∀ χ : (ZMod N)ˣ →* towerˣ, χ (-1) = 1 → (∀ t, χ t ^ 2 = 1) → HasQuadraticUnit np χ)
    (f : Functions N) {x : tower} (power : x ^ 2 = fieldEmbedding N f.toMul.val) :
    ∃ (u : Functions N) (k : ℕ) (c : ℚˣ) (h : Functions N),
      openDivisor np.ne' u = 0 ∧ rationalFourierPattern 2 N u = 0 ∧ k ≤ 1 ∧
      f = Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c) +
        u + k • jMinus1728 N + 2 • h := by
  have nx : x ≠ 0 := fun z ↦ (map_ne_zero _).mpr f.toMul.ne_zero (power.symm.trans (by rw [z]; norm_num))
  obtain ⟨k, χ, _, even, sq, lawX⟩ := tower_multiplier_odd_level np odd nx _ power
  obtain ⟨u, y, e, unit, zero, py, lawY⟩ := realize χ even sq
  have pp : (x * y) ^ 2 = fieldEmbedding N (f + u).toMul.val := by
    change (x * y) ^ 2 = fieldEmbedding N (f.toMul.val * u.toMul.val)
    rw [mul_pow, power, py, map_mul]
  have law (g : Gamma0 N) : modularSlash g.val (x * y) =
      (signCharacter tower g.val : tower) ^ (k + e) * (x * y) := by
    rw [map_mul, lawX, lawY, pow_add]
    have ss : (χ (diagonalUnit N g) : tower) ^ 2 = 1 := congrArg Units.val (sq _)
    linear_combination (signCharacter tower g.val : tower)^k * (signCharacter tower g.val : tower)^e * x * y * ss
  obtain ⟨c, h, fac⟩ := rational_factor_of_sign np (f + u) pp (k + e) law
  let j := jMinus1728 N
  let t := (k + e) / 2
  let r := (k + e) % 2
  have euclid : k + e = r + 2 * t := (Nat.mod_add_div (k + e) 2).symm
  have js : (k + e) • j = r • j + 2 • (t • j) := by
    conv_lhs => rw [euclid, add_nsmul, mul_smul]
  refine ⟨-u, r, c, h + t • j, by rw [map_neg, unit, neg_zero], by rw [map_neg, zero, neg_zero],
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)), ?_⟩
  change f + u = _ + (k + e) • j + 2 • h at fac
  rw [js] at fac
  change f = _ + -u + r • j + 2 • _
  calc
    f = (f + u) - u := (add_sub_cancel_right _ _).symm
    _ = _ := by rw [fac]; abel

end OggCES.J0.DyadicCharacter

