module

public import OggCES.AnalyticConstancy
public import OggCES.LevelComparison
public import OggCES.UnitPatterns
public import OggCES.WeierstrassUnitPart

/-! # Fourier comparison for rational modular units

A meromorphic Fourier series over ℤₚ is a fraction of integral series.
A nonzero scalar and powers of the Fourier variable do not change its
normalized Weierstrass unit. Comparing with the Fourier expansion of a
positive power of a rational modular unit now calculates its exponents
before reduction modulo p, even if p divides the exponent of the power.
-/

@[expose] public section
noncomputable section

namespace OggCES.J0
namespace Weierstrass

open PowerSeries
variable {p : ℕ} [Fact p.Prime]

abbrev scalar (a : ℤ_[p]) (ha : a ≠ 0) : (Frac p)ˣ :=
  seriesUnit (C a) ((map_ne_zero_iff _ C_injective).mpr ha)

/-- A fraction with leading scalar a/d, Fourier order b, and integral
normalized model u has precisely the indicated normalized unit. -/
theorem unitPart_of_laurent {z : (Frac p)ˣ} (b : ℤ) (u : (PowerSeries ℤ)ˣ)
    (h1 : constantCoeff u.val = 1) (h : ∃ (a d : ℤ_[p]) (ha : a ≠ 0) (hd : d ≠ 0),
      z = scalar a ha / scalar d hd * (parameter p)^b *
        Units.map ((algebraMap (Series p) (Frac p)).comp
          (PowerSeries.map (Int.castRingHom ℤ_[p]))).toMonoidHom u) :
    (unitPart z).val = PowerSeries.map (Int.castRingHom ℤ_[p]) u.val := by
  obtain ⟨a,d,ha,hd,rfl⟩ := h
  let v := Units.map (PowerSeries.map (Int.castRingHom ℤ_[p])).toMonoidHom u
  have hv : constantCoeff v.val = 1 := by
    change (constantCoeff ((PowerSeries.map (Int.castRingHom ℤ_[p])) u.val)) = 1
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h1, map_one]
  change (unitPart (scalar a ha / scalar d hd * parameter p ^ b *
    Units.map (algebraMap (Series p) (Frac p)).toMonoidHom v)).val = v.val
  rw [mul_assoc, map_mul, map_div, unitPart_constant a ha, unitPart_constant d hd, div_self', one_mul,
    unitPart_laurent _ _ hv]

end Weierstrass

namespace LargePrime

open UpperHalfPlane Function
open scoped MatrixGroups Manifold

variable {F Y : Type*} [AddCommGroup F] [AddCommGroup Y]

/-- Rational realization and comparison of the actual Laurent series,
including its nonzero scalar and integer order. -/
structure FourierComparison (p N : ℕ) [Fact p.Prime] (v : F →+ Y)
    (expansion : F →+ Additive (Weierstrass.Frac p)ˣ) where
  represents : F → (ℍ → ℂ) → Prop
  rationalLift : ∀ (H : ℍ → ℂ) (b : ℤ) (u : (PowerSeries ℤ)ˣ),
    MDiff H → (∀ z, H z ≠ 0) →
    (∀ g : SL(2,ℤ), g ∈ CongruenceSubgroup.Gamma0 N → ∀ z : ℍ, H (g • z) = H z) →
    (∀ g, MeromorphicAt (cuspGerm N H g) 0) → PowerSeries.constantCoeff u.val = 1 →
    AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ H z / (Periodic.qParam 1 z)^b)) 0 →
    qExpansion 1 (fun z : ℍ ↦ H z / (Periodic.qParam 1 z)^b) =
      PowerSeries.map (Int.castRingHom ℂ) u.val → ∃ f, represents f H
  open_divisor : ∀ f H, represents f H → MDiff H → (∀ z, H z ≠ 0) → v f = 0
  powers : ∀ f H, represents f H → ∀ m : ℕ, represents (m • f) (H^m)
  laurent : ∀ f H, represents f H → ∀ (c : ℂ) (b : ℤ) (u : (PowerSeries ℤ)ˣ),
    c ≠ 0 → PowerSeries.constantCoeff u.val = 1 →
    AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ H z / (c*(Periodic.qParam 1 z)^b))) 0 →
    qExpansion 1 (fun z : ℍ ↦ H z / (c*(Periodic.qParam 1 z)^b)) =
      PowerSeries.map (Int.castRingHom ℂ) u.val →
    ∃ (a d : ℤ_[p]) (ha : a ≠ 0) (hd : d ≠ 0), (expansion f).toMul =
      Weierstrass.scalar a ha / Weierstrass.scalar d hd * (Weierstrass.parameter p)^b *
        Units.map ((algebraMap (Weierstrass.Series p) (Weierstrass.Frac p)).comp
          (PowerSeries.map (Int.castRingHom ℤ_[p]))).toMonoidHom u

/-- Rational units on the open curve realized by functions with meromorphic
extensions at the cusps and denominator-invariant valuations. -/
structure AnalyticUnitShape (p N : ℕ) [Fact p.Prime] (v : F →+ Y)
    (expansion : F →+ Additive (Weierstrass.Frac p)ˣ) extends FourierComparison p N v expansion where
  unitValue : ∀ f : F, v f = 0 → ∃ H, represents f H ∧ MDiff H ∧ (∀ z, H z ≠ 0) ∧
    (∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, H (g • z) = H z) ∧
    ∀ hN : 0 < N, ∃ y : LevelDivisors N → ℤ, ∀ g, HasCuspOrder N H g (y (cuspLevelDivisor N hN g))

namespace AnalyticUnitShape

variable {p N : ℕ} [Fact p.Prime] {v : F →+ Y} {expansion : F →+ Additive (Weierstrass.Frac p)ˣ}

def toAnalyticComparison (A : AnalyticUnitShape p N v expansion) :
    AnalyticComparison p N v ((Weierstrass.pattern p).comp expansion) where
  represents := A.represents
  rationalLift := A.rationalLift
  open_divisor := A.open_divisor
  integral_expansion f H h b u h1 holq he n _ := by
    have hf := A.laurent f H h 1 b u one_ne_zero h1 (by simpa using holq) (by simpa using he)
    change EulerRoot.pattern p _ n = _
    rw [Weierstrass.unitPart_of_laurent b u h1 hf]

/-- The normalized ℤₚ-unit of f^m is the base change of an explicit
integral eta series. Here m can be divisible by p. -/
private theorem raw_shape (A : AnalyticUnitShape p N v expansion) (hN : 0 < N)
    (f : F) (hf : v f = 0) :
    let e := fun n : ℕ ↦ EulerRoot.exponents ((Weierstrass.unitPart (expansion f).toMul).val) (n-1)
    (∀ n > 0, e n = e (n.gcd N)) ∧ (∀ n > 0, N ∣ n → e n = 0) := by
  dsimp only
  obtain ⟨H,rep,hol,nz,inv,cusp⟩ := A.unitValue f hf
  obtain ⟨y,orders⟩ := cusp hN
  obtain ⟨m,hm,all⟩ := modularUnit_degree_and_eta_power N hN
  obtain ⟨_,a,c,weight,hc,eqn⟩ := all H y hol nz inv orders
  let r := fun d ↦ 24*a d
  let b := ∑ d ∈ N.divisors, (d : ℤ)*a d
  have hb : ∑ d ∈ N.divisors, (d : ℤ)*r d = 24*b := by
    simp only [b, Finset.mul_sum, r]
    apply Finset.sum_congr rfl
    intro d _
    ring
  obtain ⟨u,h1,hu⟩ := normalizedEtaProduct_qExpansion_integral N r b hb
  have norm : (fun z : ℍ ↦ (H^m) z / (c * (Periodic.qParam 1 z)^b)) =
      normalizedEtaProduct N r b := by
    funext z
    change H z ^ m / _ = _
    rw [eqn z]
    exact mul_div_mul_left _ _ hc
  have comp := A.laurent _ _ (A.powers _ _ rep m) c b u hc h1
    (by rw [norm]; exact analyticAt_normalizedEtaProduct N r b hb) (by rw [norm]; exact hu)
  let U := (Weierstrass.unitPart (expansion f).toMul).val
  have U0 : PowerSeries.constantCoeff U = 1 := Weierstrass.constant_unitPart _
  have Um : U^m = PowerSeries.map (Int.castRingHom ℤ_[p]) u.val := by
    have la := Weierstrass.unitPart_of_laurent b u h1 comp
    rw [map_nsmul] at la
    change (Weierstrass.unitPart ((expansion f).toMul ^ m)).val = _ at la
    simpa [U] using la
  have series := padic_exponents_of_eta_qExpansion p u.val hu (fun z ↦ by
    rw [normalizedEtaProduct, etaProduct_eq_leading_mul_unit N r b hb z]
    exact mul_div_cancel_left₀ _ (zpow_ne_zero b (Periodic.qParam_ne_zero _)))
  apply eulerPattern_of_eta_power hN hm r (by simp [r, ← Finset.mul_sum, weight])
  intro n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he := EulerRoot.product_nsmul (EulerRoot.exponents U) m
  rw [EulerRoot.product_exponents U U0, Um] at he
  have h := congrArg (fun g ↦ EulerRoot.exponents g i) he
  simpa [EulerRoot.exponents_product, series, nsmul_eq_mul, U] using h

private theorem reduce {u : F} (n : ℕ) (hn : 0 < n) :
    ((Weierstrass.pattern p).comp expansion) u n =
      PadicInt.toZMod (EulerRoot.exponents ((Weierstrass.unitPart (expansion u).toMul).val) (n-1)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

/-- The unit pattern in the actual p-adic fraction field depends only on
the greatest common divisor with the level. -/
theorem shape (A : AnalyticUnitShape p N v expansion) (hN : 0 < N) (u : F) (hu : v u = 0)
    (n : ℕ) (hn : 0 < n) :
    ((Weierstrass.pattern p).comp expansion) u n = ((Weierstrass.pattern p).comp expansion) u (n.gcd N) := by
  rw [reduce n hn, reduce _ (Nat.gcd_pos_of_pos_right n hN)]
  exact congrArg PadicInt.toZMod ((A.raw_shape hN u hu).1 n hn)

theorem vanishes (A : AnalyticUnitShape p N v expansion) (hN : 0 < N) (u : F) (hu : v u = 0)
    (n : ℕ) (hn : 0 < n) (hd : N ∣ n) : ((Weierstrass.pattern p).comp expansion) u n = 0 := by
  rw [reduce n hn, ← map_zero PadicInt.toZMod]
  exact congrArg PadicInt.toZMod ((A.raw_shape hN u hu).2 n hn hd)

end AnalyticUnitShape
end LargePrime
end OggCES.J0
