import OggCES.CubicEvenParameter
import OggCES.CubicDeepInteriorOrder

/-! # Analytic and coarse cubic divisibility at even levels -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IsDedekindDomain Polynomial UpperHalfPlane WithZero GlobalTate ComplexFourier CongruenceFourier
open CubicCharacter IntegralFourier FourierDivisor
open scoped Polynomial
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

private theorem interior_256 {N : ℕ} (np : 0 < N) (z : ℍ) :
    interiorValuation np z (256 : field ℚ N np.ne') = 1 := by
  have sep : (256 : ℚ[X]).Separable := by
    simpa only [map_ofNat] using (separable_C (256 : ℚ)).mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  have no : aeval (analyticJ z) (256 : ℚ[X]) ≠ 0 := by rw [map_ofNat]; norm_num
  have ord := interior_polynomial_order np (256 : ℚ[X]) (by norm_num) sep z
  rw [if_neg no, map_ofNat] at ord
  have nz : interiorValuation np z (256 : field ℚ N np.ne') ≠ 0 :=
    (_root_.map_ne_zero _).mpr (by norm_num)
  rw [← exp_log nz, show log (interiorValuation np z (256 : field ℚ N np.ne')) = 0 by omega, exp_zero]

/-- The scaling of analytic orders over any rational interior place of X₀(N)
is prime to three when N is even. The marked two-torsion parameter has order one over j=0. -/
theorem even_lift_scale_prime_to_three {N : ℕ} (np : 0 < N) (even : 2 ∣ N)
    (v : HeightOneSpectrum (affineRing ℚ N np.ne')) (z : ℍ) (m : ℤ) (pos : 0 < m)
    (scale : ∀ x : field ℚ N np.ne', -log (interiorValuation np z x) =
      m * -log (v.valuation (field ℚ N np.ne') x)) : ¬ (3 : ℤ) ∣ m := by
  by_cases zero : analyticJ z = 0
  · obtain ⟨x, eqn⟩ := even_level_parameter even
    have coord : functionHom np.ne' (rationalJ N) = polynomialBase ℚ N np.ne' X := by
      apply Subtype.ext
      exact (polynomialBase_X ℚ N np.ne').symm
    have rel := congrArg (functionHom np.ne') eqn
    simp only [map_div₀, map_mul, map_ofNat, map_pow, map_sub, map_one, coord] at rel
    have ord : -log (interiorValuation np z (polynomialBase ℚ N np.ne' X)) = 3 := by
      simpa only [aeval_X, zero, if_true, jIndex, Nat.cast_ofNat] using
        interior_polynomial_order np X X_ne_zero separable_X z
    have one := simple_parameter_of_cubic_order (interiorValuation np z) (interior_256 np z) rel ord
    have dvd : m ∣ (1 : ℤ) := ⟨_, one.symm.trans (scale (functionHom np.ne' x))⟩
    exact fun bad ↦ (by decide : ¬(3 : ℤ) ∣ 1) (bad.trans dvd)
  · obtain ⟨_, _, _, dvd⟩ := dilated_index_multiple np np (r := 1) one_pos (by simp) v z m pos scale
    have idp : dilatePoint 1 one_pos z = z := by apply UpperHalfPlane.ext; simp [dilatePoint]
    rw [idp] at dvd
    intro bad
    have impossible := bad.trans dvd
    unfold jIndex at impossible
    rw [if_neg zero] at impossible
    split_ifs at impossible <;> norm_num at impossible

/-- For even positive levels the analytic group A(N) equals A′(N), which uses the
orders of the open divisor on the actual coarse curve. -/
theorem open_iff_interior_even {N : ℕ} (np : 0 < N) (even : 2 ∣ N) (f : Functions N) :
    LargePrime.Allowed (openDivisor np.ne') 3 f ↔ InteriorMultiple 3 f := by
  refine ⟨interior_of_open np f, ?_⟩
  intro inside
  apply (openDivisor_multiple_iff np.ne' f 3).mpr
  intro v
  obtain ⟨z, m, pos, _, scale⟩ := OpenPlace.closed_point_lift np v
  have e := inside z
  change (3 : ℤ) ∣ -log (towerValuation z (rationalFixedEmbedding N f.toMul.val).val) at e
  rw [towerValuation_rational np, scale] at e
  exact ((show Prime (3 : ℤ) by norm_num).dvd_mul.mp e).resolve_left
    (even_lift_scale_prime_to_three np even v z m pos scale)

end OggCES.J0.CubicDescent

