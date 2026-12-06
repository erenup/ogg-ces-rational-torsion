import OggCES.SupportedRationalFactor

/-! # Integral p-adic Euler exponents of rational modular functions -/

noncomputable section
namespace OggCES.J0.RationalFourier
open IntegralFourier Weierstrass PowerSeries

variable (p : ℕ) [Fact p.Prime]

/-- The exponent of 1−q^(i+1) in the normalized Weierstrass unit part.
This homomorphism retains every power of p. -/
def integralExponent (N i : ℕ) : Functions N →+ ℤ_[p] :=
  (AddMonoidHom.mk' (fun u : Additive (Frac p)ˣ => EulerRoot.exponents (unitPart u.toMul).val i) (by
    intro u v
    change EulerRoot.exponents (unitPart (u.toMul*v.toMul)).val i = _
    rw [map_mul,Units.val_mul,EulerRoot.exponents_mul _ _ (constant_unitPart _) (constant_unitPart _)]
    rfl)).comp ((padic p).comp (fourier N))

/-- Rational constants have zero integral exponents, also before reduction. -/
theorem integralExponent_scalar (N i : ℕ) (c : ℚˣ) :
    integralExponent p N i (.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)) = 0 := by
  let q : ℚ := c.val
  have ha : (q.num : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr c.ne_zero)
  have hb : (q.den : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  let a := LargePrime.integralConstant (q.num : ℤ_[p]) ha
  let b := LargePrime.integralConstant (q.den : ℤ_[p]) hb
  let u := ((padic p).comp (fourier N)) (.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c))
  have hv : u.toMul = a / b := by
    apply Units.ext
    change specialize ℤ_[p] (q : K) = algebraMap (Series p) _ (C (q.num : ℤ_[p])) /
      algebraMap (Series p) _ (C (q.den : ℤ_[p]))
    rw [map_ratCast,Rat.cast_def]
    congr 1 <;> simp
  change EulerRoot.exponents (unitPart u.toMul).val i = 0
  rw [hv,map_div,show unitPart a = 1 from unitPart_constant _ ha,
    show unitPart b = 1 from unitPart_constant _ hb,div_one,Units.val_one,← EulerRoot.product_zero,EulerRoot.exponents_product]

/-- At modulus p^a vanishing of the residue is exactly integral divisibility. -/
theorem exponent_residue_zero_iff (a : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow a x = 0 ↔ (p:ℤ_[p])^a ∣ x := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]

end OggCES.J0.RationalFourier

