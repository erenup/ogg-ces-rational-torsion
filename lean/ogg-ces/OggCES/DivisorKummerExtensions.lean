import OggCES.DividedDivisorKummerClass
import OggCES.KummerRadicandEquiv

/-! # The generic Kummer extension of a nonzero divided divisor class -/

noncomputable section
namespace OggCES.J0.CompactWeil
open Polynomial AlgebraicGeometry NormalizedCharts GlobalTate OggCES.Kummer
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)

local notation "K" => field k N hn
local notation "C₀" => model k N hn
local instance : Algebra k K := (field k N hn).toSubalgebra.algebra

/-- If the divided divisor class is nonzero, the prime-degree Kummer
polynomial is irreducible for every scalar twist. In particular the degree-two
generic algebra in the dyadic argument is a field. -/
theorem irreducible_scalar_twist_of_divided_class_ne_zero (p : ℕ) (hp : p.Prime)
    (u : Kˣ) (d : Weil C₀) (ud : fourierPrincipal k N hn (Additive.ofMul u) = p • d)
    (nonzero : (QuotientAddGroup.mk' (principal k N hn).range) d ≠ 0) (a : kˣ) :
    Irreducible (X^p - Polynomial.C (algebraMap k K a.val * u.val)) := by
  apply X_pow_sub_C_irreducible_of_prime hp
  intro x hx
  let scalar := Units.map (algebraMap k K).toMonoidHom
  have nx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hx
    exact (mul_ne_zero (scalar a).ne_zero u.ne_zero) hx.symm
  let h := Units.mk0 x nx
  have ph : h^p = scalar a * u := Units.ext hx
  have rep : u = scalar a⁻¹ * ((1:Kˣ)*h^p) := by
    rw [one_mul, ph, map_inv, inv_mul_cancel_left]
  have one : fourierPrincipal k N hn (Additive.ofMul (1:Kˣ)) = p • (0:Weil C₀) := by
    rw [nsmul_zero]
    exact map_zero _
  apply nonzero
  exact ((divided_divisor_class_eq_iff k N hn p hp.ne_zero u 1 d 0 ud one).mpr ⟨a⁻¹,h,rep⟩).trans (map_zero _)

/-- Equality of the two divided classes supplies a base-field scalar and
an isomorphism of their generic algebras carrying the generator to the
specified meromorphic multiple of the second generator. -/
theorem exists_kummer_extension_twist (n : ℕ) (nn : n ≠ 0)
    (u v : Kˣ) (d e : Weil C₀)
    (ud : fourierPrincipal k N hn (Additive.ofMul u) = n • d)
    (ve : fourierPrincipal k N hn (Additive.ofMul v) = n • e)
    (same : (QuotientAddGroup.mk' (principal k N hn).range) d = (QuotientAddGroup.mk' (principal k N hn).range) e) :
    ∃ (c : kˣ) (h : Kˣ) (E : powerAlgebra n u.val ≃ₐ[K] powerAlgebra n (algebraMap k K c.val * v.val)),
      E (AdjoinRoot.root (X^n - Polynomial.C u.val)) =
        algebraMap K _ h.val * AdjoinRoot.root (X^n - Polynomial.C (algebraMap k K c.val * v.val)) := by
  obtain ⟨c,h,eqn⟩ := (divided_divisor_class_eq_iff k N hn n nn u v d e ud ve).mp same
  let b := algebraMap k K c.val*v.val
  have eq' : u.val = h.val^n * b := by
    calc
      _ = algebraMap k K c.val * (v.val*h.val^n) := congrArg Units.val eqn
      _ = _ := by dsimp only [b]; ring
  obtain ⟨E,hE,_⟩ := exists_rescale_equiv n u.val b h eq'
  exact ⟨c,h,E,hE⟩

end OggCES.J0.CompactWeil

