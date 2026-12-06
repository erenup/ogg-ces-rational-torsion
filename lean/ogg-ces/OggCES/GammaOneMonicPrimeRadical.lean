import OggCES.GammaOneTowerRootAtInfinity
import OggCES.GammaOneCongruenceRadicals

/-! # Exact rational radicals normalized by their leading Fourier coefficient -/

noncomputable section

namespace OggCES.J1.Fourier

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier
open OggCES.J1.Cuspidal

/-- Leading coefficient in the width-one rational Fourier field. -/
def rationalLeadingCoeff (N : ℕ) : x1FunctionField N →* ℚ where
  toFun f := f.val.leadingCoeff
  map_one' := HahnSeries.leadingCoeff_one
  map_mul' f g := HahnSeries.leadingCoeff_mul f.val g.val

theorem rationalLeadingCoeff_ratCast (N : ℕ) (c : ℚ) :
    rationalLeadingCoeff N (c : x1FunctionField N) = c := by
  have eqn : (x1FunctionField N).val (c : x1FunctionField N) =
      HahnSeries.C c := (map_ratCast _ c).trans (by simpa only [Rat.cast_id] using
        (map_ratCast (HahnSeries.C : ℚ →+* LaurentSeries ℚ) c).symm)
  calc
    _ = ((x1FunctionField N).val (c : x1FunctionField N)).leadingCoeff := rfl
    _ = (HahnSeries.C c : LaurentSeries ℚ).leadingCoeff := congrArg HahnSeries.leadingCoeff eqn
    _ = c := HahnSeries.leadingCoeff_of_single

/-- A monic rational Fourier expansion absorbs the rational scalar in a power
factorization: division of the root by its own leading coefficient suffices. -/
theorem exact_power_of_monic {N n : ℕ} (f h : (x1FunctionField N)ˣ) (c : ℚ)
    (fac : f.val = (c : x1FunctionField N)*h.val^n)
    (monic : rationalLeadingCoeff N f.val = 1) : ∃ b : (x1FunctionField N)ˣ, f = b^n := by
  let a := rationalLeadingCoeff N h.val
  have ha : a ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr (fun e ↦ h.ne_zero (Subtype.ext e))
  have co := (congrArg (rationalLeadingCoeff N) fac).symm.trans monic
  rw [map_mul, map_pow, rationalLeadingCoeff_ratCast] at co
  have scalar : c = (a⁻¹)^n := by
    calc
      c = 1/(a^n) := (eq_div_iff (pow_ne_zero n ha)).mpr co
      _ = _ := by rw [one_div, inv_pow]
  let b : x1FunctionField N := ((a⁻¹ : ℚ) : x1FunctionField N)*h.val
  have nb : b ≠ 0 := mul_ne_zero (Rat.cast_ne_zero.mpr (inv_ne_zero ha)) h.ne_zero
  refine ⟨Units.mk0 b nb, Units.ext ?_⟩
  change f.val = (((a⁻¹ : ℚ) : x1FunctionField N)*h.val)^n
  rw [fac, scalar, Rat.cast_pow, mul_pow]

/-- A monic ratio on a prime-power curve is an exact rational power. Both
tower roots are constructed when the numerator has a congruence radical and
the denominator is an open unit of zero Euler pattern. -/
theorem exact_factor_by_monic_unit {N p k ℓ : ℕ} [NeZero N] [Fact p.Prime] [Fact ℓ.Prime]
    (hk : 0 < k) (level : N = p^k) (cop : p.Coprime ℓ) (a u : (x1FunctionField N)ˣ)
    (rootA : ∃ y : tower, y^ℓ = (towerEmbedding N a.val).val)
    (unit : ∀ w : GeometricPlace N, 0 ≤ w.ord (geometricJ N) →
      w.ord (rationalFunctionHom (x1FunctionField N) u.val) = 0)
    (zero : ∀ m > 0, pattern N ℓ (.ofMul u) m = 0)
    (div : (ℓ : ℤ) ∣ (infinityPlace N).ord (rationalFunctionHom (x1FunctionField N) a.val) -
      (infinityPlace N).ord (rationalFunctionHom (x1FunctionField N) u.val))
    (ma : rationalLeadingCoeff N a.val = 1) (mu : rationalLeadingCoeff N u.val = 1) :
    ∃ b : (x1FunctionField N)ˣ, a = u*b^ℓ := by
  subst N
  let N := p^k
  let E := (slashFixed (Gamma1 N)).subtype.comp (towerEmbedding N)
  let I := rationalFunctionHom (x1FunctionField N)
  let w := infinityPlace N
  let Q := a/u
  have np := (Fact.out : ℓ.Prime).pos
  obtain ⟨y, hy⟩ := rootA
  have vanish : pattern N ℓ (.ofMul u) = 0 := by
    funext m
    cases m with
    | zero => rfl
    | succ m => exact zero _ (Nat.succ_pos _)
  have orders (v : GeometricPlace N) (hv : 0 ≤ v.ord (geometricJ N)) :
      (ℓ:ℤ) ∣ v.ord (I u.val) := by rw [show v.ord (I u.val) = 0 from unit v hv]; exact dvd_zero _
  obtain ⟨v, hv⟩ := (congruence_radicals_of_pattern N ℓ 1 one_pos u orders).1 vanish
  have eqn : E Q.val = (y/v)^ℓ := by
    rw [Units.val_div_eq_div_val, map_div₀, div_pow, hy, hv]
    rfl
  have nz : y/v ≠ 0 := fun h ↦ (map_ne_zero E).mpr Q.ne_zero
    (eqn.trans (by rw [h,zero_pow np.ne']))
  have dq : (ℓ:ℤ) ∣ w.ord (I Q.val) := by
    rw [Units.val_div_eq_div_val, map_div₀, div_eq_mul_inv,
      w.ord_mul ((map_ne_zero I).mpr a.ne_zero) (inv_ne_zero ((map_ne_zero I).mpr u.ne_zero)),
      w.ord_inv, ← sub_eq_add_neg]
    exact div
  obtain ⟨h, c, _, fac⟩ := rational_factor_of_tower_root_cusp_order hk np cop Q
    (Units.mk0 (y/v) nz) eqn dq
  have mq : rationalLeadingCoeff N Q.val = 1 := by
    have e := congrArg (fun x : (x1FunctionField N)ˣ ↦ rationalLeadingCoeff N x.val)
      (div_mul_cancel a u)
    change rationalLeadingCoeff N (Q.val*u.val) = rationalLeadingCoeff N a.val at e
    calc
      _ = rationalLeadingCoeff N Q.val * 1 := (mul_one _).symm
      _ = rationalLeadingCoeff N Q.val * rationalLeadingCoeff N u.val := congrArg (_*·) mu.symm
      _ = rationalLeadingCoeff N (Q.val*u.val) := (map_mul _ _ _).symm
      _ = rationalLeadingCoeff N a.val := e
      _ = 1 := ma
  obtain ⟨b, power⟩ := exact_power_of_monic Q h c fac mq
  exact ⟨b, (mul_div_cancel u a).symm.trans (congrArg (u*·) power)⟩

end OggCES.J1.Fourier
