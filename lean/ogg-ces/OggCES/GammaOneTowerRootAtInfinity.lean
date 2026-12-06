import OggCES.EvenTowerRational
import OggCES.GammaOneNormCharacters
import OggCES.GammaOneHeckeInfinity
import OggCES.GammaOneRationalRadicals
import OggCES.ReciprocityCentralRigidity

/-! # Descent of congruence radicals at the rational cusp of a prime-power level -/

noncomputable section

namespace OggCES.J1.Fourier

open AlgebraicCurve ModularCurve ModularGroup CongruenceSubgroup
open OggCES.J0 CongruenceFourier OggCES.J1.Cuspidal OggCES.J1.Dilation
open scoped MatrixGroups

private theorem eq_of_power_and_leadingCoeff {n : ℕ} (hn : 0 < n)
    {x y : PuiseuxAmbient} (hx : x ≠ 0) (hp : y^n = x^n)
    (hl : y.leadingCoeff = x.leadingCoeff) : y = x := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let ζ := RationalTranslation.phase n
  have prim : IsPrimitiveRoot (HahnSeries.C ζ : PuiseuxAmbient) n :=
    (RationalTranslation.phase_primitive hn).map_of_injective
      (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective
  have unit : (y/x)^n = 1 := by rw [div_pow, hp, div_self (pow_ne_zero _ hx)]
  obtain ⟨a, _, ea⟩ := prim.eq_pow_of_pow_eq_one unit
  have eqn : HahnSeries.C (ζ^a) * x = y := by
    rw [map_pow, ea, div_mul_cancel₀ _ hx]
  have coeff := (congrArg HahnSeries.leadingCoeff eqn).trans hl
  rw [HahnSeries.leadingCoeff_mul, HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single] at coeff
  have one : ζ^a = 1 := mul_right_cancel₀ (HahnSeries.leadingCoeff_ne_zero.mpr hx)
    (coeff.trans (one_mul _).symm)
  simpa only [one, map_one, one_mul] using eqn.symm

/-- If translation by a fixes an n-th power, it fixes the root when a times
the leading Fourier exponent is an integer. The order may be negative. -/
theorem translate_fixed_of_width_order {n : ℕ} (hn : 0 < n) {x : tower} (nx : x ≠ 0) (a : ℤ)
    (fixed : modularSlash (T^a) (x^n) = x^n)
    (integral : ∃ k : ℤ, (a : ℚ)*x.val.order = k) : modularSlash (T^a) x = x := by
  obtain ⟨k,hk⟩ := integral
  have powers : Multiplicative.ofAdd x.val.order ^ a = Multiplicative.ofAdd (1 : ℚ) ^ k := by
    apply Multiplicative.toAdd.injective
    simpa [zsmul_eq_mul] using hk
  have phase : translationCharacter (Multiplicative.ofAdd (1 : ℚ)) ^ k = 1 := (integralCharacter k).property
  apply Subtype.ext
  apply eq_of_power_and_leadingCoeff hn (fun h => nx (Subtype.ext h))
  · exact congrArg Subtype.val ((map_pow (modularSlash (T^a)) x n).symm.trans fixed)
  · rw [DyadicCharacter.slashT_val,DyadicCharacter.leadingCoeff_twist,MonoidHom.zpow_apply,
      ← map_zpow,powers,map_zpow,phase,Units.val_one,one_mul]

/-- A congruence radical at level Γ₁(pᵏ) with integral order at infinity
is fixed by the whole level group whenever its exponent is coprime to p. -/
theorem fixed_of_integral_root_order {p k n : ℕ} [Fact p.Prime] (hk : 0 < k)
    (hn : 0 < n) (cop : p.Coprime n) (y : towerˣ)
    (fixed : y.val^n ∈ slashFixed (Gamma1 (p^k)))
    (j : ℤ) (ord : y.val.val.order = j) :
    y.val ∈ slashFixed (Gamma1 (p^k)) := by
  let H := Gamma1 (p^k)
  let χ := radicalCharacter hn y fixed
  have tors (g : H) : χ g ^ n = 1 := by
    apply Units.ext
    change (modularSlash g.val y.val / y.val)^n = 1
    rw [div_pow, ← map_pow, fixed g.val g.property, div_self (pow_ne_zero _ y.ne_zero)]
  obtain ⟨t, per⟩ := exists_principal_fixed y.val
  have period (g : H) (hg : g.val ∈ Gamma t) : χ g = 1 := by
    apply Units.ext
    change modularSlash g.val y.val / y.val = 1
    rw [per g.val hg, div_self y.ne_zero]
  have inc : Gamma (p^k) ≤ H := by
    intro g hg
    obtain ⟨aa, _, cc, dd⟩ := Gamma_mem.mp hg
    exact (Gamma1_mem _ _).mpr ⟨aa, dd, cc⟩
  obtain ⟨ψ, ext, _⟩ := extend_congruence_character hk (dvd_pow_self p hk.ne') cop
    inc le_rfl χ tors t.property period
  have hT : T ∈ H := by change T ∈ Gamma1 (p^k); rw [Gamma1_mem]; simp [T]
  have translated : modularGroupAction T y.val = y.val := by
    have powEq : (modularGroupAction T y.val)^n = y.val^n := by
      rw [← map_pow]
      exact fixed T⁻¹ (H.inv_mem hT)
    apply Subtype.ext
    exact eq_of_power_and_leadingCoeff hn (fun h ↦ y.ne_zero (Subtype.ext h))
      (congrArg Subtype.val powEq) (CubicDescent.integral_translate_lead y.val y.ne_zero j ord)
  have inv : ψ T⁻¹ = 1 := by
    rw [ext ⟨T⁻¹, H.inv_mem hT⟩]
    apply Units.ext
    change modularGroupAction T y.val / y.val = 1
    rw [translated, div_self y.ne_zero]
  have one := modular_hom_trivial_of_translation ψ (by simpa only [map_inv, inv_eq_one] using inv)
  intro g hg
  have eqn := (ext ⟨g, hg⟩).symm.trans (one g)
  have ratio : modularSlash g y.val / y.val = 1 := congrArg Units.val eqn
  exact ((div_eq_iff y.ne_zero).mp ratio).trans (one_mul _)

/-- For a nonzero rational function on X₁(pᵏ), a congruence n-th root
descends up to a rational scalar if the order at ∞ is divisible by n. -/
theorem rational_factor_of_tower_root_cusp_order {p k n : ℕ} [Fact p.Prime]
    [NeZero (p^k)] (hk : 0 < k) (hn : 0 < n) (cop : p.Coprime n)
    (f : (x1FunctionField (p^k))ˣ) (y : towerˣ)
    (eqn : (towerEmbedding (p^k) f.val).val = y.val^n)
    (div : (n : ℤ) ∣ (infinityPlace (p^k)).ord
      (rationalFunctionHom (x1FunctionField (p^k)) f.val)) :
    ∃ h : (x1FunctionField (p^k))ˣ, ∃ c : ℚ, c ≠ 0 ∧
      f.val = (c : x1FunctionField (p^k))*h.val^n := by
  obtain ⟨j, hj⟩ := div
  have ord := congrArg (fun z : tower ↦ z.val.order) eqn
  change (towerEmbedding (p^k) f.val).val.val.order = (y.val.val^n).order at ord
  rw [GoodHecke.tower_infinity_order _ _ f.ne_zero, hj, Int.cast_mul, Int.cast_natCast,
    HahnSeries.order_pow, nsmul_eq_mul] at ord
  have integral := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℚ) ≠ 0) ord.symm
  have fixed := fixed_of_integral_root_order hk hn cop y (eqn ▸ (towerEmbedding (p^k) f.val).property) j integral
  obtain ⟨h, c, nc, fac⟩ := rational_radical_up_to_scalar hn y.val y.ne_zero fixed f.val eqn
  have nh : h ≠ 0 := fun e ↦ f.ne_zero (fac.trans (by rw [e, zero_pow hn.ne', mul_zero]))
  exact ⟨Units.mk0 h nh, c, nc, fac⟩

end OggCES.J1.Fourier
