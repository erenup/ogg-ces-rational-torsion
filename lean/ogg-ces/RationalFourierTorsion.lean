/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalFourierCoordinates
import RationalTorsionClasses
import P2M.Sol.S_ModularCurve_kroneckerCongruence_norm_heckeBetaBar

/-!
# The good-prime Fourier equations for rational torsion on the modular Jacobian

For one divisor representing a given point, the torsion function and every
Hecke correction can be taken in the integral Fourier field. The product over
the translated expansions is an equality of Laurent series at every good prime.
-/

noncomputable section

namespace OggCES.J0.RationalFourier

open AlgebraicCurve IntegralFourier ModularCurve

local notation "Qbar" => AlgebraicClosure ℚ

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Embed an integral Fourier coordinate into the geometric modular function field. -/
def geometric (N : ℕ) [NeZero N] : jField N →+* modularFunctionFieldBar N :=
  (rationalFunctionHom (modularFunctionFieldFull N)).comp (fieldEquiv N).toRingHom

@[simp] theorem coe_geometric (N : ℕ) [NeZero N] (f : jField N) :
    (geometric N f : LaurentSeries Qbar) = coeffEmb Qbar (laurent f.val) := rfl

open P2MW.S_ModularCurve_kroneckerCongruence_norm_heckeBetaBar.W6FK2 in
/-- At a good prime the norm on the actual geometric function field is the
product of the translated Fourier expansions and the remaining dilation. -/
theorem qExpand_primeHeckeNorm (N : ℕ) [NeZero N] (p : Nat.Primes) (h : ¬ p.val ∣ N)
    (ζ : Qbarˣ) (hζ : IsPrimitiveRoot (ζ : Qbar) p.val) (f : modularFunctionFieldBar N) :
    qExpand Qbar p.val (primeHeckeNorm N p f : LaurentSeries Qbar) =
      (∏ i ∈ Finset.range p.val, qTwist (ζ ^ i) (f : LaurentSeries Qbar)) *
        qExpand Qbar p.val (qExpand Qbar p.val (f : LaurentSeries Qbar)) := by
  obtain ⟨w, hw⟩ := exists_AL N p.val h
  have H := qExpand_norm h hζ w hw (heckeBetaBar Qbar N p.val f)
  rw [AL_beta hw, coe_heckeAlphaBar, coe_heckeBetaBar] at H
  have eq : zu hζ = ζ := Units.ext rfl
  rw [eq] at H
  exact H

/-- A single function cuts out the torsion multiple of a fixed divisor.
For this same function the explicit translated-product equations hold
simultaneously at all good primes, including the torsion prime when it is good. -/
theorem exists_fourier_functions_of_primary_point (N : ℕ) [NeZero N] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (odd : 2 < ℓ) (x : JZero N)
    (fixed : ∀ σ : Gal(Qbar/ℚ), σ • x = x) (a : ℕ) (kill : ℓ ^ a • x = 0) :
    ∃ D : Divisor.degZero (K := Qbar) (F := modularFunctionFieldBar N),
      Pic0.mk D = x ∧
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois (modularFunctionFieldFull N) σ • D.val = D.val) ∧
      ∃ f : jField N, f ≠ 0 ∧
        (∀ v : Place Qbar (modularFunctionFieldBar N), (ℓ ^ a • D.val) v = v.ord (geometric N f)) ∧
        ∀ p : Nat.Primes, ¬ p.val ∣ N → ∃ g : jField N, g ≠ 0 ∧
          (∀ v : Place Qbar (modularFunctionFieldBar N),
            (primeHeckeDivisor N p D.val - (p.val + 1) • D.val) v = v.ord (geometric N g)) ∧
          ∃ c : ℚ, c ≠ 0 ∧ ∀ ζ : Qbarˣ, IsPrimitiveRoot (ζ : Qbar) p.val →
            (∏ i ∈ Finset.range p.val, qTwist (ζ ^ i) (geometric N f : LaurentSeries Qbar)) *
                qExpand Qbar p.val (qExpand Qbar p.val (geometric N f : LaurentSeries Qbar)) =
              qExpand Qbar p.val
                ((algebraMap ℚ (modularFunctionFieldBar N) c *
                    (geometric N f ^ (p.val + 1) * geometric N g ^ (ℓ ^ a)) :
                  modularFunctionFieldBar N) : LaurentSeries Qbar) := by
  obtain ⟨D, hD, hfixed, F, hF, hdiv, hecke⟩ :=
    exists_rational_functions_of_primary_point N hℓ odd x fixed a kill
  obtain ⟨f, rfl⟩ := (fieldEquiv N).surjective F
  refine ⟨D, hD, hfixed, f, fun h => hF (h ▸ map_zero _), hdiv, ?_⟩
  intro p good
  obtain ⟨G, hG, hdG, c, hc, norm⟩ := hecke p good
  obtain ⟨g, rfl⟩ := (fieldEquiv N).surjective G
  refine ⟨g, fun h => hG (h ▸ map_zero _), hdG, c, hc, ?_⟩
  intro ζ hζ
  rw [← qExpand_primeHeckeNorm N p good ζ hζ, show primeHeckeNorm N p (geometric N f) = _
    from norm]
  rfl

end OggCES.J0.RationalFourier
