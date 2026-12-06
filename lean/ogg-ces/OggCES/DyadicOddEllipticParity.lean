import OggCES.DyadicOddLevelKernel

/-! # The elliptic obstruction for squares in the congruence tower -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier FourierDivisor IntegralFourier CubicCharacter LargePrime PadicDisc

/-- The parity divisor of a tower square on the actual open curve is either
zero or that of j−1728. The same exponent works at every closed point. -/
theorem odd_tower_square_divisor {N : ℕ} (np : 0 < N) (odd : Odd N)
    (f : Functions N) {x : tower} (power : x ^ 2 = fieldEmbedding N f.toMul.val) :
    ∃ (k : ℕ) (h : Functions N), k ≤ 1 ∧ openDivisor np.ne' f =
      k • openDivisor np.ne' (jMinus1728 N) + 2 • openDivisor np.ne' h := by
  obtain ⟨u, k, c, h, unit, _, small, fac⟩ := quadratic_kernel_odd_level np odd f power
  refine ⟨k, h, small, ?_⟩
  simp only [fac, map_add, map_nsmul, rational_constant_open_divisor np, unit, zero_add]

/-- Any two simple elliptic places of j−1728 have the same parity of
order for a rational function acquiring a square root in the tower. -/
theorem odd_tower_square_elliptic_parity {N : ℕ} (np : 0 < N) (odd : Odd N)
    (f : Functions N) {x : tower} (power : x ^ 2 = fieldEmbedding N f.toMul.val)
    {v w : IsDedekindDomain.HeightOneSpectrum (GlobalTate.affineRing ℚ N np.ne')}
    (hv : openDivisor np.ne' (jMinus1728 N) v = 1) (hw : openDivisor np.ne' (jMinus1728 N) w = 1) :
    Even (openDivisor np.ne' f v - openDivisor np.ne' f w) := by
  obtain ⟨k, h, _, eqn⟩ := odd_tower_square_divisor np odd f power
  refine ⟨openDivisor np.ne' h v - openDivisor np.ne' h w, ?_⟩
  simp only [eqn, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, hv, hw, mul_one]
  ring

/-- In the absence of elliptic points of order two, every rational
function acquiring a square root in the tower is a rational modular unit
times a rational square, with no condition on its open divisor. -/
theorem odd_tower_square_splits_of_no_elliptic {N : ℕ} (np : 0 < N) (odd : Odd N)
    (noRoot : ¬∃ a : ZMod N, a ^ 2 = -1) (f : Functions N) {x : tower}
    (power : x ^ 2 = fieldEmbedding N f.toMul.val) : Splits (openDivisor np.ne') 2 f := by
  obtain ⟨u, k, c, h, unit, _, _, fac⟩ := quadratic_kernel_odd_level np odd f power
  obtain ⟨v, w, dv, jw⟩ := jMinus1728_split_of_no_root np noRoot
  let C := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)
  refine ⟨C + u + k • v, h + k • w, ?_, ?_⟩
  · simp only [C, map_add, map_nsmul, rational_constant_open_divisor np, unit, dv, nsmul_zero, zero_add]
  · change f = C + u + k • v + 2 • (h + k • w)
    change f = C + u + k • jMinus1728 N + 2 • h at fac
    rw [fac, jw, nsmul_add, smul_comm k 2]
    abel

end OggCES.J0.DyadicCharacter

