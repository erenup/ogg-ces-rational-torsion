import OggCES.DyadicCoarseJShift
import OggCES.CubicTwistInteriorOrders

/-! # Identifying the modular unit from the interior order calculation -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open UpperHalfPlane WithZero CongruenceFourier CubicCharacter CubicDescent IntegralFourier FourierDivisor

theorem open_divisor_zero_of_interior_orders {N : ℕ} (np : 0 < N) (u : Functions N)
    (ord : ∀ z : ℍ, -log (towerValuation z (fieldEmbedding N u.toMul.val)) = 0) : openDivisor np.ne' u = 0 := by
  ext v
  obtain ⟨z, m, hm, _, scale⟩ := OpenPlace.closed_point_lift np v
  have atZ := ord z
  change -log (towerValuation z (rationalFixedEmbedding N u.toMul.val).val) = 0 at atZ
  rw [towerValuation_rational np, scale, mul_eq_zero] at atZ
  exact atZ.resolve_left hm.ne'

theorem interior_order_nsmul {N : ℕ} (n : ℕ) (f : Functions N) (z : ℍ) :
    -log (towerValuation z (fieldEmbedding N (n • f).toMul.val)) =
      (n : ℤ) * -log (towerValuation z (fieldEmbedding N f.toMul.val)) := by
  change -log (towerValuation z (fieldEmbedding N (f.toMul.val^n))) = _
  rw [map_pow, map_pow, log_pow, nsmul_eq_mul, mul_neg]

/-- The correction by the elliptic factor makes the remaining divisor vanish
at every open closed point, including points with nontrivial stabilizer. -/
theorem unit_decomposition_of_interior {N : ℕ} (np : 0 < N) (f h : Functions N) (b : ℕ)
    (zord : ℍ → ℤ)
    (fo : ∀ z : ℍ, -log (towerValuation z (fieldEmbedding N f.toMul.val)) = 2 * zord z)
    (ho : ∀ z : ℍ, -log (towerValuation z (fieldEmbedding N h.toMul.val)) =
      zord z - (if analyticJ z = 1728 then (b : ℤ) else 0)) :
    ∃ u : Functions N, openDivisor np.ne' u = 0 ∧ f = u + (b : ℤ) • jMinus1728 N + 2 • h := by
  let u := f - b • jMinus1728 N - 2 • h
  refine ⟨u, open_divisor_zero_of_interior_orders np u (fun z ↦ ?_), ?_⟩
  · dsimp only [u]
    rw [interior_order_sub, interior_order_sub, interior_order_nsmul, interior_order_nsmul,
      fo, ho, interior_order_jMinus1728 np]
    split <;> push_cast <;> omega
  · change f = (f - b • jMinus1728 N - 2 • h) + (b : ℤ) • jMinus1728 N + 2 • h
    rw [natCast_zsmul]
    abel

end OggCES.J0.DyadicCharacter

