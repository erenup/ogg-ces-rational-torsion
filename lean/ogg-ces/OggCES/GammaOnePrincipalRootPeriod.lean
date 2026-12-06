import OggCES.GammaOnePrincipalCharacterValues
import OggCES.GammaOneConjugationDefects
import OggCES.RationalTranslation

/-! # A principal congruence period for the exceptional root characters in Dj1 -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open CongruenceSubgroup OggCES.J0 OggCES.J0.DyadicCharacter OggCES.J0.CubicCharacter
open scoped MatrixGroups

/-- An invariant quadratic or cubic character on Γ(p), p≥5, kills Γ(pℓ).
In the cubic case the chosen primitive root only labels its three values. -/
theorem invariant_small_prime_period {p ℓ : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    (small : ℓ=2 ∨ ℓ=3) (χ : Gamma p →* rootsOfUnity ℓ ℂ) (inv : Invariant χ)
    (g : Gamma p) (mem : g.val ∈ Gamma ℓ) : χ g = 1 := by
  apply Subtype.ext
  rcases small with rfl | rfl
  · rcases invariant_quadratic large χ inv with zero | sign
    · exact zero g
    · exact (sign g).trans (sign_principal_two ℂ mem)
  · have hζ := RationalTranslation.phase_primitive (r:=3) (by decide)
    obtain ⟨i, _, val⟩ := invariant_ternary (a:=1) large χ inv _
      (hζ.isUnit_unit (by decide : (3:ℕ) ≠ 0))
    change (χ g).val = (1 : ℂˣ)
    simpa only [modularCharacter_principal mem, toAdd_one, ZMod.val_zero, pow_zero, one_pow] using val g

/-- Congruence periods for every conjugation difference force the original
small character to have a single explicit period. -/
theorem small_period_of_differences {p ℓ : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    (small : ℓ=2 ∨ ℓ=3) (cop : p.Coprime ℓ) (χ : Gamma p →* rootsOfUnity ℓ ℂ)
    (period : ∀ d : SL(2,ℤ), ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t →
      conjugationDifference χ d k = 1)
    (g : Gamma p) (mem : g.val ∈ Gamma (p*ℓ)) : χ g = 1 := by
  have tors (k : Gamma p) : (χ k)^ℓ=1 := Subtype.ext ((mem_rootsOfUnity ℓ _).mp (χ k).property)
  apply invariant_small_prime_period large small χ
    (invariant_of_congruence_differences large cop χ tors period) g
  exact TraceCongruence.gamma_anti (dvd_mul_left ℓ p) mem

end OggCES.J1.PrincipalCharacter
