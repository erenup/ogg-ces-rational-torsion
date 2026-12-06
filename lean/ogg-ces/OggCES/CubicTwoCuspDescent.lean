import OggCES.RamifiedCubicKernel
import OggCES.OrdinaryTowerRoot
import OggCES.CDTIntegerTheorem
import OggCES.EvenTowerRational

/-! # Descent of a congruence cube from orders at infinity and zero -/

noncomputable section
namespace OggCES.J0.CubicCharacter
open CongruenceFourier IntegralFourier CongruenceSubgroup ModularGroup Matrix
open scoped MatrixGroups

private theorem integral_phase {a : ℤ} {r : ℚ} {k : ℤ} (h : (a : ℚ) * r = k) :
    translationCharacter (Multiplicative.ofAdd r) ^ a = 1 := by
  have e : Multiplicative.ofAdd r ^ a = Multiplicative.ofAdd (1 : ℚ) ^ k := by
    apply Multiplicative.toAdd.injective
    simpa [zsmul_eq_mul] using h
  have trivial : translationCharacter (Multiplicative.ofAdd (1 : ℚ)) = 1 := by
    have h1 : (translationCharacter^(1 : ℤ)) (Multiplicative.ofAdd (1 : ℚ)) = 1 := (integralCharacter 1).property
    rw [MonoidHom.zpow_apply, _root_.zpow_one] at h1
    exact h1
  rw [← map_zpow, e, map_zpow, trivial, _root_.one_zpow]

private theorem cusp_multiplier {x : tower} (nx : x ≠ 0) (a : ℤ) {u : MuThree}
    (law : modularSlash (T^a) x = towerScalar u * x)
    (ord : ∃ k : ℤ, (a : ℚ) * x.val.order = k) : u = 1 := by
  obtain ⟨k, hk⟩ := ord
  have coeff := congrArg (fun z : tower => z.val.coeff x.val.order) law
  change (modularSlash (T^a) x).val.coeff x.val.order =
    ((towerScalar u).val * x.val).coeff x.val.order at coeff
  rw [DyadicCharacter.slashT_coeff, integral_phase hk, Units.val_one, one_mul,
    towerScalar_val, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at coeff
  apply Subtype.ext
  apply Units.ext
  exact mul_right_cancel₀ (HahnSeries.coeff_order_eq_zero.not.mpr (fun h => nx (Subtype.ext h)))
    (coeff.symm.trans (one_mul _).symm)

private theorem lower_exchange (N : ℕ) :
    (lowerGenerator N).val * S = S * T^(-(N : ℤ)) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, coe_S]
  change !![1,0;(N : ℤ)*1,1] * !![0,-1;1,0] = !![0,-1;1,0] * !![1,-(N : ℤ);0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- If a rational function has a cube root in the congruence tower, it is a
rational constant times a cube on X₀(N) when its order at infinity is
divisible by three and, for 3 ∣ N, its width-N order at zero is as well. -/
theorem rational_cube_of_cusp_orders {N : ℕ} (pos : 0 < N) (f : jField N) (nf : f ≠ 0)
    (root : ∃ x : tower, x^3 = fieldEmbedding N f)
    (infty : ∃ i : ℤ, (fieldEmbedding N f).val.order = 3*(i : ℚ))
    (zero : 3 ∣ N → ∃ j : ℤ, (N : ℚ)*(modularSlash S (fieldEmbedding N f)).val.order = 3*(j : ℚ)) :
    ∃ (c : ℚ) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧ f = (c : jField N)*h^3 := by
  obtain ⟨x, cube⟩ := root
  have nx : x ≠ 0 := fun h => (map_ne_zero (fieldEmbedding N)).mpr nf (cube.symm.trans (by simp [h]))
  obtain ⟨i, hi⟩ := infty
  rw [← cube] at hi
  change (x.val^3).order = 3*(i : ℚ) at hi
  rw [HahnSeries.order_pow, nsmul_eq_mul] at hi
  have upper {u : MuThree} (law : modularSlash T x = towerScalar u * x) : u = 1 := by
    apply cusp_multiplier nx 1 (by simpa only [zpow_one] using law)
    exact ⟨i, by push_cast at hi ⊢; linarith⟩
  have fixed : x ∈ slashFixed (Gamma0 N) := by
    by_cases three : 3 ∣ N
    · obtain ⟨χ, _, _, _, law⟩ := cubic_tower_character x nx f cube
      have upperValue : χ (translation N) = 1 := upper (law (translation N))
      let y := modularSlash S x
      have yc : y^3 = modularSlash S (fieldEmbedding N f) := by rw [← cube, map_pow]
      obtain ⟨j, hj⟩ := zero three
      rw [← yc] at hj
      change (N : ℚ) * (y.val^3).order = 3*(j : ℚ) at hj
      rw [HahnSeries.order_pow, nsmul_eq_mul] at hj
      have lowerLaw : modularSlash (T^(-(N : ℤ))) y = towerScalar (χ (lowerGenerator N)) * y := by
        change modularSlash (T^(-(N : ℤ))) (modularSlash S x) = _ * modularSlash S x
        rw [← modularSlash_mul, ← lower_exchange, modularSlash_mul, law, map_mul, slash_towerScalar]
      have lowerValue : χ (lowerGenerator N) = 1 := by
        apply cusp_multiplier ((map_ne_zero (modularSlash S)).mpr nx) (-(N : ℤ)) lowerLaw
        refine ⟨-j, ?_⟩
        change ((-(N : ℤ) : ℤ) : ℚ)*y.val.order = ((-j : ℤ) : ℚ)
        push_cast at hj ⊢
        linear_combination -hj / 3
      exact fixed_of_parabolics pos three nx cube (by rw [law, upperValue, map_one, one_mul])
        (by rw [law, lowerValue, map_one, one_mul])
    · obtain ⟨k, law⟩ := unramified_tower_multiplier three x nx f cube
      have e : thetaTwo T ^ k.val = 1 := upper (law (translation N))
      have ek := congrArg exponent e
      have hk : k = 0 := by simpa [exponent_nat_power, thetaTwo_T_exponent] using ek
      intro g hg
      rw [law ⟨g, hg⟩, hk]
      simp
  obtain ⟨h, c, nc, fac⟩ := rational_radical_up_to_scalar pos (by decide : 0 < 3) x nx fixed f cube.symm
  have eqn : f = (c : jField N)*h^3 := Subtype.ext fac
  exact ⟨c,h,nc,fun z => nf (by simp [z] at eqn; exact eqn),eqn⟩

/-- The integer unbounded-denominators theorem supplies the congruence cube
from the actual affine divisor and the normalized ternary Fourier pattern. -/
theorem rational_cube_of_zero_pattern_and_cusp_orders {N : ℕ} (pos : 0 < N) (f : jField N)
    (nf : f.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible pos.ne' f 3)
    (pattern : Weierstrass.pattern 3 (Additive.ofMul (PadicDisc.fourierUnit 3 f nf)) = 0)
    (infty : ∃ i : ℤ, (fieldEmbedding N f).val.order = 3*(i : ℚ))
    (zero : 3 ∣ N → ∃ j : ℤ, (N : ℚ)*(modularSlash S (fieldEmbedding N f)).val.order = 3*(j : ℚ)) :
    ∃ (c : ℚ) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧ f = (c : jField N)*h^3 :=
  rational_cube_of_cusp_orders pos f (fun h => nf (congrArg Subtype.val h))
    (PadicDisc.ordinary_tower_root_of_integerCDT CDT.WeakFields.integerCDT pos f nf divisor pattern) infty zero

end OggCES.J0.CubicCharacter

