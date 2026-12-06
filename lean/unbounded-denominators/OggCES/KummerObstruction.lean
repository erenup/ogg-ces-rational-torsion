module

public import OggCES.KummerGalois
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic

/-!
# Descent of an invariant power class

This is the obstruction-vanishing argument of Steps 2 and 3 of Lemma D, at
the level of units of a finite Galois extension. A direct cocycle calculation
avoids constructing the two connecting maps into group cohomology.
-/

@[expose] public section

namespace OggCES.KummerGalois

variable {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- Choose roots of the ratios g(x)/x. Their failure to form a cocycle
is an n-th root of unity. Any equivariant homomorphism killing these roots of
unity therefore turns the chosen roots into an actual cocycle. -/
theorem cocycle_of_killing_roots (n : ℕ) (x : A) (root : G → A)
    (hr : ∀ g, root g ^ n = g • x / x) (F : A →* A)
    (commutes : ∀ (g : G) a, F (g • a) = g • F a)
    (kills : ∀ ζ, ζ ^ n = 1 → F ζ = 1) :
    groupCohomology.IsMulCocycle₁ (fun g ↦ F (root g)) := by
  intro g h
  have hz : (root (g*h) / ((g • root h) * root g)) ^ n = 1 := by
    rw [div_pow, mul_pow, ← smul_pow', hr, hr, hr, smul_div', mul_smul]
    simp
  have eqn := kills _ hz
  rwa [map_div, map_mul, commutes, div_eq_one] at eqn

private theorem extract_coprime_power {B : Type*} [CommGroup B]
    (ι : B →* A) (n s : ℕ) (hcop : n.Coprime s) (x t : A) (b : B)
    (hx : x ^ s = ι b * t ^ n) : ∃ c : B, ∃ h : A, x = ι c * h ^ n := by
  obtain ⟨i, j, hij⟩ := hcop.isCoprime
  refine ⟨b ^ j, x ^ i * t ^ j, ?_⟩
  have e : (n : ℤ)*i + (s : ℤ)*j = 1 := by simpa [mul_comm] using hij
  calc
    x = x ^ ((n : ℤ)*i + (s : ℤ)*j) := by rw [e, zpow_one]
    _ = (x ^ n) ^ i * (x ^ s) ^ j := by rw [zpow_add, zpow_mul, zpow_mul]; simp
    _ = ι (b ^ j) * (x ^ i * t ^ j) ^ n := by rw [hx, map_zpow, mul_zpow, mul_pow]; group; ac_rfl

section Galois

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- A power class on L invariant under Gal(L/K) and a commuting arithmetic
action descends to K when that action raises roots of unity to the
(s+1)-st power and gcd(s,n)=1. In the modular application n=ℓ≥5 and s=3.
The arithmetic action here is after correcting by the geometric inner
automorphism; no action is required to fix K pointwise. -/
theorem invariant_power_class_descends (n s : ℕ) (hcop : n.Coprime s)
    (τ : Lˣ →* Lˣ) (commutes : ∀ (g : Gal(L/K)) a, τ (g • a) = g • τ a)
    (onRoots : ∀ ζ : Lˣ, ζ ^ n = 1 → τ ζ = ζ ^ (s+1))
    (x : Lˣ) (geom : ∀ g : Gal(L/K), ∃ h : Lˣ, g • x / x = h ^ n)
    (arith : ∃ h : Lˣ, τ x / x = h ^ n) :
    ∃ b : Kˣ, ∃ h : Lˣ, x = Units.map (algebraMap K L).toMonoidHom b * h ^ n := by
  let F : Lˣ →* Lˣ := powMonoidHom (s+1) / τ
  have hF (a : Lˣ) : F a = a ^ (s+1) / τ a := rfl
  have eqv (g : Gal(L/K)) (a : Lˣ) : F (g • a) = g • F a := by
    simp only [hF, commutes, smul_div', smul_pow']
  choose root hroot using geom
  have hc := cocycle_of_killing_roots n x root (fun g ↦ (hroot g).symm) F eqv
    (fun ζ hζ ↦ by rw [hF, onRoots ζ hζ, div_self'])
  have hFr (g : Gal(L/K)) : F (root g) ^ n = g • F x / F x := by
    rw [← map_pow, ← hroot, map_div, eqv]
  obtain ⟨b, y, hb⟩ := descend_of_lifted_cocycle (K := K) n (F x) _ hc hFr
  obtain ⟨z, hz⟩ := arith
  apply extract_coprime_power (Units.map (algebraMap K L).toMonoidHom) n s hcop x (y*z) b
  rw [hF, pow_succ, div_eq_iff_eq_mul.mp hz, mul_div_mul_right_eq_div] at hb
  simpa only [mul_pow, mul_assoc] using div_eq_iff_eq_mul.mp hb

/-- Inner conjugacy suffices in the modular situation. Twisting σ by t⁻¹
makes the arithmetic action commute with the geometric Galois group. -/
theorem large_prime_class_descends {ℓ : ℕ} (hp : ℓ.Prime) (hℓ : 5 ≤ ℓ)
    (σ : Lˣ ≃* Lˣ) (t : Gal(L/K))
    (inner : ∀ (g : Gal(L/K)) a, σ (g • a) = (t*g*t⁻¹) • σ a)
    (geoRoots : ∀ (g : Gal(L/K)) (ζ : Lˣ), ζ ^ ℓ = 1 → g • ζ = ζ)
    (cycl : ∀ ζ : Lˣ, ζ ^ ℓ = 1 → σ ζ = ζ ^ 4)
    (x : Lˣ) (geom : ∀ g : Gal(L/K), ∃ h : Lˣ, g • x / x = h ^ ℓ)
    (arith : ∃ h : Lˣ, σ x / x = h ^ ℓ) :
    ∃ b : Kˣ, ∃ h : Lˣ, x = Units.map (algebraMap K L).toMonoidHom b * h ^ ℓ := by
  let τ : Lˣ →* Lˣ := (MulDistribMulAction.toMonoidHom Lˣ t⁻¹).comp σ.toMonoidHom
  have hτ (a : Lˣ) : τ a = t⁻¹ • σ a := rfl
  have cop := (Nat.coprime_primes hp Nat.prime_three).2 (show ℓ ≠ 3 by omega)
  refine invariant_power_class_descends ℓ 3 cop τ ?_ ?_ x geom ?_
  · intro g a
    simp only [hτ, inner, ← mul_smul]
    congr 1
    group
  · intro ζ hζ
    rw [hτ, cycl ζ hζ, smul_pow', geoRoots _ _ hζ]
  · obtain ⟨k, hk⟩ := arith
    obtain ⟨v, hv⟩ := geom t⁻¹
    refine ⟨(t⁻¹ • k) * v, ?_⟩
    rw [hτ, mul_pow, ← smul_pow', ← hk, ← hv, smul_div']
    simp

end Galois

end OggCES.KummerGalois
