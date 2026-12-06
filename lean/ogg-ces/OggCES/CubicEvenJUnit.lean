import OggCES.CubicEvenParameter
import OggCES.TernaryRealizedFactorization

/-! # The rational j-factor is a modular unit times a cube at every even level -/

noncomputable section
namespace OggCES.J0.CubicDescent
open GlobalTate IntegralFourier CubicCharacter FourierDivisor TernaryUnits LargePrime WithZero Polynomial
open scoped Polynomial
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

private theorem denominator_unit {K : Type*} [Field K] (V : Valuation K ℤᵐ⁰) {J c x : K}
    (bounded : V J ≤ 1) (unit : V c = 1) (eqn : J*(x-1) = c*x^3) : V (x-1) = 1 := by
  have e := congrArg V eqn
  simp only [map_mul, map_pow, unit, one_mul] at e
  have hx : V x ≤ 1 := by
    by_contra! large
    have den : V (x-1) = V x := V.map_sub_eq_of_lt_left (by simpa only [map_one] using large)
    rw [den] at e
    exact (lt_self_pow₀ large (by decide : 1 < 3)).not_ge
      (e.symm.le.trans (mul_le_of_le_one_left' bounded))
  refine le_antisymm (V.map_sub_le hx (map_one V).le) ?_
  by_contra! small
  have vx : V x = 1 := by
    simpa only [sub_add_cancel, map_one] using V.map_add_eq_of_lt_right
      (show V (x-1) < V 1 from by simpa only [map_one] using small)
  rw [vx, one_pow] at e
  exact ((mul_le_of_le_one_left' (a := V (x-1)) bounded).trans_lt small).ne e

/-- The marked two-torsion parameter makes the j-factor in Lemma K a rational
modular unit times a cube on X₀(N), for every positive even N. -/
theorem splits_j_even {N : ℕ} (np : 0 < N) (even : 2 ∣ N) : Splits (openDivisor np.ne') 3 (jUnit N) := by
  obtain ⟨x, eqn⟩ := even_level_parameter even
  have nj : rationalJ N ≠ 0 := (jUnit N).toMul.ne_zero
  have nx : x ≠ 0 := fun e ↦ nj (eqn.trans (by simp [e]))
  have nd : x-1 ≠ 0 := fun e ↦ nj (eqn.trans (by simp [e]))
  let y := (256 : jField N)/(x-1)
  let u : Functions N := Additive.ofMul (Units.mk0 y (div_ne_zero (by norm_num) nd))
  let h : Functions N := Additive.ofMul (Units.mk0 x nx)
  refine ⟨u, h, ?_, Additive.toMul.injective (Units.ext (eqn.trans (by change 256*x^3/(x-1) = y*x^3; dsimp [y]; ring)))⟩
  let R := affineRing ℚ N np.ne'
  let K := field ℚ N np.ne'
  let φ := functionHom np.ne'
  have coord : φ (rationalJ N) = algebraMap R K (algebraMap ℚ[X] R X) := by
    rw [← IsScalarTower.algebraMap_apply ℚ[X] R K]
    exact Subtype.ext (polynomialBase_X ℚ N np.ne').symm
  have rel := congrArg φ ((eq_div_iff nd).mp eqn)
  simp only [map_mul, map_sub, map_one, map_ofNat, map_pow] at rel
  ext v
  let V := v.valuation K
  have bound : V (φ (rationalJ N)) ≤ 1 := by rw [coord]; exact v.valuation_le_one _
  let c : ℚˣ := Units.mk0 256 (by norm_num)
  have cv := DFunLike.congr_fun (PadicDisc.rational_constant_open_divisor np c) v
  change -log (V (φ (algebraMap ℚ (jField N) (256 : ℚ)))) = 0 at cv
  rw [map_ofNat, map_ofNat] at cv
  have nc : V (256 : K) ≠ 0 := (_root_.map_ne_zero _).mpr (by norm_num)
  have unit : V (256 : K) = 1 := by rw [← exp_log nc, show log (V (256 : K)) = 0 by omega, exp_zero]
  have du := denominator_unit V bound unit rel
  change -log (V (φ (256/(x-1)))) = 0
  rw [map_div₀, map_sub, map_one, map_ofNat, map_div₀, unit, du, div_one, log_one, neg_zero]

/-- At an even level a modular unit realizing the cubic Euler pattern suffices
for factorization, including at levels where three divides the index. -/
theorem splits_even_of_realized {N : ℕ} (np : 0 < N) (even : 2 ∣ N) (f : Functions N)
    (allowed : Allowed (openDivisor np.ne') 3 f) (mem : PadicDisc.rationalFourierPattern 3 N f ∈ realized np) :
    Splits (openDivisor np.ne') 3 f := by
  by_cases nine : 9 ∣ N
  · exact splits_nine_of_realized np nine f allowed mem
  obtain ⟨u, k, h, du, fac⟩ := factor_with_j_of_realized np nine f allowed mem
  obtain ⟨v, w, dv, ej⟩ := splits_j_even np even
  refine ⟨u + k.val • v, k.val • w + h, by rw [map_add, du, map_nsmul, dv, nsmul_zero, add_zero], ?_⟩
  rw [fac, ej, nsmul_add, nsmul_add, smul_comm k.val 3]
  abel

end OggCES.J0.CubicDescent

