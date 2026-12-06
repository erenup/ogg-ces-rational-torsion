import OggCES.CubicEllipticOrderAdjustment
import OggCES.EllipticOrderCorollaries
import OggCES.OpenPlaceSeparation

/-! # Divisors supported on elliptic points of the coarse modular curve

At a simple zero of the marker j or j−1728, the multiplicity of the
analytic valuation is respectively divisible by three or two. This permits
one to pass from the function form of the elliptic-point corollaries
to their divisor form on the rational affine curve.
-/

noncomputable section
namespace OggCES.J0.EllipticDivisors

open WithZero IsDedekindDomain GlobalTate ComplexFourier CongruenceFourier
  IntegralFourier FourierDivisor CubicCharacter CubicDescent TernaryUnits
  DyadicCharacter
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

/-- Divisibility of all coarse orders away from the simple zeros of a
marker implies divisibility of every interior order if the analytic orders
of the marker are divisible. -/
theorem interior_of_orders_away_from_simple {N n : ℕ} (np : 0 < N)
    (marker f : Functions N) (hm : InteriorMultiple n marker)
    (away : ∀ v, openDivisor np.ne' marker v ≠ 1 → (n : ℤ) ∣ openDivisor np.ne' f v) :
    InteriorMultiple n f := by
  intro z
  let R := affineRing ℚ N np.ne'
  let K := field ℚ N np.ne'
  let w := interiorValuation np z
  let F := functionHom np.ne' f.toMul.val
  let J := functionHom np.ne' marker.toMul.val
  have bounded := interior_bounded np z
  change (n : ℤ) ∣ -log (towerValuation z (rationalFixedEmbedding N f.toMul.val).val)
  rw [towerValuation_rational np]
  change (n : ℤ) ∣ -log (w F)
  by_cases h : ∃ t : R, t ≠ 0 ∧ w (algebraMap R K t) < 1
  · obtain ⟨t, nt, ht⟩ := h
    obtain ⟨v, ev, _⟩ := OpenPlaceSeparation.exists_center_of_small w bounded nt ht
    obtain ⟨m, _, scale⟩ := OpenPlaceSeparation.order_multiplier v ev
    rw [scale F]
    by_cases simple : openDivisor np.ne' marker v = 1
    · have dz := hm z
      change (n : ℤ) ∣ -log (towerValuation z (rationalFixedEmbedding N marker.toMul.val).val) at dz
      rw [towerValuation_rational np] at dz
      change (n : ℤ) ∣ -log (w J) at dz
      change -log (v.valuation K J) = 1 at simple
      rw [scale J, simple, mul_one] at dz
      exact dvd_mul_of_dvd_left dz _
    · exact dvd_mul_of_dvd_right (away v simple) _
  · have unit (r : R) (nr : r ≠ 0) : w (algebraMap R K r) = 1 :=
      le_antisymm (bounded r) (le_of_not_gt fun lt => h ⟨r, nr, lt⟩)
    obtain ⟨a, b, nb, hab⟩ := IsFractionRing.div_surjective R F
    rw [← hab, map_div₀]
    by_cases na : a = 0
    · simp [na]
    · rw [unit _ na, unit _ (mem_nonZeroDivisors_iff_ne_zero.mp nb)]
      simp

/-- If interior functions have uniform residues at two simple zeros of a
marker, any divisor supported on those simple zeros that is divisible
modulo principal divisors must have uniform residues at those two points. -/
theorem residue_of_divisible_class {N n : ℕ} (np : 0 < N) (marker : Functions N)
    (hm : InteriorMultiple n marker)
    (D : HeightOneSpectrum (affineRing ℚ N np.ne') →₀ ℤ)
    (supp : ∀ t, openDivisor np.ne' marker t ≠ 1 → D t = 0)
    {v w : HeightOneSpectrum (affineRing ℚ N np.ne')}
    (uniform : ∀ f : Functions N, InteriorMultiple n f →
      (n : ℤ) ∣ openDivisor np.ne' f v - openDivisor np.ne' f w)
    (divisible : ∃ E f, D = n • E + openDivisor np.ne' f) :
    (n : ℤ) ∣ D v - D w := by
  obtain ⟨E, f, eqn⟩ := divisible
  have coord (t) : D t = (n : ℤ) * E t + openDivisor np.ne' f t := by
    rw [eqn, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  have inside := interior_of_orders_away_from_simple np marker f hm (by
    intro t ht
    refine ⟨-E t, ?_⟩
    have val := coord t
    rw [supp t ht] at val
    linarith only [val, mul_neg (n : ℤ) (E t)])
  obtain ⟨k, hk⟩ := uniform f inside
  refine ⟨E v - E w + k, ?_⟩
  rw [coord v, coord w, mul_add, mul_sub]
  linarith only [hk]

/-- Divisor form of the order-three elliptic-point corollary. The affine
restriction removes all rational cuspidal divisors. -/
theorem cubic_divisor_obstruction {N : ℕ} (np : 0 < N) (good : GoodFactors N)
    (D : HeightOneSpectrum (affineRing ℚ N np.ne') →₀ ℤ)
    (supp : ∀ t, openDivisor np.ne' (jUnit N) t ≠ 1 → D t = 0)
    {v w : HeightOneSpectrum (affineRing ℚ N np.ne')}
    (hv : openDivisor np.ne' (jUnit N) v = 1) (hw : openDivisor np.ne' (jUnit N) w = 1)
    (different : ¬(3 : ℤ) ∣ D v - D w) :
    ¬∃ E f, D = 3 • E + openDivisor np.ne' f :=
  fun h => different (residue_of_divisible_class np _ (j_triple_interior np) D supp
    (fun f hf => elliptic_orders_mod_three np good f hf hv hw) h)

/-- Divisor form of the order-two elliptic-point corollary at odd levels. -/
theorem odd_divisor_obstruction {N : ℕ} (np : 0 < N) (odd : Odd N)
    (D : HeightOneSpectrum (affineRing ℚ N np.ne') →₀ ℤ)
    (supp : ∀ t, openDivisor np.ne' (jMinus1728 N) t ≠ 1 → D t = 0)
    {v w : HeightOneSpectrum (affineRing ℚ N np.ne')}
    (hv : openDivisor np.ne' (jMinus1728 N) v = 1) (hw : openDivisor np.ne' (jMinus1728 N) w = 1)
    (different : ¬(2 : ℤ) ∣ D v - D w) :
    ¬∃ E f, D = 2 • E + openDivisor np.ne' f :=
  fun h => different (residue_of_divisible_class np _ (even_interior_jMinus1728 np) D supp
    (fun f hf => (odd_interior_elliptic_parity np odd f hf hv hw).two_dvd) h)

end OggCES.J0.EllipticDivisors

