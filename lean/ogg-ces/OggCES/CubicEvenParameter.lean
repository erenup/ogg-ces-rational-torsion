import OggCES.CDTMarkedTwoRational
import OggCES.CubicRationalFactors

/-! # A rational parameter at j = 0 on even levels -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier CongruenceFourier CubicCharacter CDTLambdaCoordinate WithZero

/-- The marked two-torsion parameter gives j=256x³/(x−1) on every even level. -/
theorem even_level_parameter {N : ℕ} (even : 2 ∣ N) :
    ∃ x : jField N, rationalJ N = 256*x^3/(x-1) := by
  obtain ⟨t, ht⟩ := markedTwo_rational_point
  change fieldEmbedding 2 t = markedTwoValue at ht
  have root : rationalJ 2 = 256*(t-3)^3/(t-4) := by
    apply (fieldEmbedding 2).injective
    rw [embedding_j, map_div₀, map_mul, map_pow, map_sub, map_sub, ht, map_ofNat, map_ofNat, map_ofNat]
    exact j_markedTwo
  let ι := Subfield.inclusion (jField_mono even)
  have eqj : ι (rationalJ 2) = rationalJ N := Subtype.ext rfl
  refine ⟨ι t-3, ?_⟩
  rw [← eqj, root, map_div₀, map_mul, map_pow, map_sub, map_sub, map_ofNat, map_ofNat, map_ofNat]
  ring_nf

/-- At an integral discrete valuation, a zero of order three of c x³/(x−1),
with c a unit, is a simple zero of x. -/
theorem simple_parameter_of_cubic_order {K : Type*} [Field K] (V : Valuation K ℤᵐ⁰) {J c x : K}
    (unit : V c = 1) (eqn : J = c*x^3/(x-1)) (ord : -log (V J) = 3) : -log (V x) = 1 := by
  have nj : J ≠ 0 := by rintro rfl; simp at ord
  have small : V J < 1 := by
    simpa only [exp_zero] using lt_exp_of_log_lt (show log (V J) < 0 by omega)
  have den : x-1 ≠ 0 := fun e ↦ nj (eqn.trans (by rw [e, div_zero]))
  have e := congrArg V ((eq_div_iff den).mp eqn)
  simp only [map_mul, map_pow, unit, one_mul] at e
  have hx : V x < 1 := by
    by_contra! large
    have ub : V (x-1) ≤ V x := by simpa only [map_one, max_eq_left large] using V.map_sub x 1
    have bad : (V x)^3 < V x := calc
      _ = V J * V (x-1) := e.symm
      _ ≤ V J * V x := mul_le_mul_of_nonneg_left ub zero_le
      _ < V x := by simpa using mul_lt_mul_of_pos_right small (zero_lt_one.trans_le large)
    exact (not_lt_of_ge (le_self_pow₀ large (by decide : 3 ≠ 0))) bad
  have vx : V (x-1) = 1 :=
    (V.map_sub_eq_of_lt_right (by rwa [map_one] : V x < V 1)).trans (map_one V)
  rw [vx, mul_one] at e
  have logs := congrArg log e
  rw [log_pow, nsmul_eq_mul] at logs
  omega

end OggCES.J0.CubicDescent

