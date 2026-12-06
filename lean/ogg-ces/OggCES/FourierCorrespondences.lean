import OggCES.FractionNorm
import OggCES.LevelComparison

/-! # Fourier expansions of good- and bad-prime correspondences

The input identities are identities of meromorphic expansions of rational
functions. The corresponding Euler pattern formulas follow from the local
norm and pullback calculations.
-/

section
noncomputable section

namespace OggCES.J0.LargePrime

open Weierstrass

variable {F F' Y Y' : Type*} [AddCommGroup F] [AddCommGroup F']
  [AddCommGroup Y] [AddCommGroup Y']

/-- The global lift and translation product, with their effects on divisors
and their Fourier expansions at the chosen cusp. -/
structure BadPrimeFourier (ℓ r : ℕ) [Fact ℓ.Prime] (v : F →+ Y) (v' : F' →+ Y')
    (fourier : F →+ Additive (Frac ℓ)ˣ) (fourier' : F' →+ Additive (Frac ℓ)ˣ) where
  lift : F →+ F'
  norm : F →+ F'
  liftDiv : Y →+ Y'
  normDiv : Y →+ Y'
  lift_divisor : ∀ f, v' (lift f) = liftDiv (v f)
  norm_divisor : ∀ f, v' (norm f) = normDiv (v f)
  lift_fourier : ∀ f, (fourier' (lift f)).toMul = (fourier f).toMul
  norm_fourier : ∀ (hr : r.Prime) f, (fourier' (norm f)).toMul =
    Units.map (expandFrac ℓ r hr.ne_zero).toMonoidHom (normFrac r (fourier f).toMul)

variable {ℓ r : ℕ} [Fact ℓ.Prime]

/-- The bad-prime translated norm on patterns follows at every index. -/
def BadPrimeFourier.toTranslationNorm {v : F →+ Y} {v' : F' →+ Y'}
    {fourier : F →+ Additive (Frac ℓ)ˣ} {fourier' : F' →+ Additive (Frac ℓ)ˣ}
    (T : BadPrimeFourier ℓ r v v' fourier fourier') (hr : r.Prime) :
    TranslationNorm ℓ r v v' ((pattern ℓ).comp fourier) ((pattern ℓ).comp fourier') where
  lift := T.lift
  norm := T.norm
  liftDiv := T.liftDiv
  normDiv := T.normDiv
  lift_divisor := T.lift_divisor
  norm_divisor := T.norm_divisor
  lift_pattern f n _ := by
    exact congrArg (fun z : (Frac ℓ)ˣ ↦ pattern ℓ (Additive.ofMul z) n) (T.lift_fourier f)
  norm_pattern f _ n _ := by
    change EulerRoot.pattern ℓ (unitPart (fourier' (T.norm f)).toMul).val n = _
    rw [T.norm_fourier hr f, unitPart_expand]
    have h := congrFun (EulerRoot.pattern_expand ℓ r hr.ne_zero _
      (constant_unitPart (normFrac r (fourier f).toMul))) n
    apply h.trans
    exact congrArg (fun e ↦ patternB r e n) (pattern_normFrac r hr (fourier f).toMul)

/-- Fourier expansion of a good-prime Hecke correspondence gives Uᵣ+Bᵣ. -/
theorem goodPrimePattern (fourier : F →+ Additive (Frac ℓ)ˣ) (T : F →+ F) (hr : r.Prime)
    (eqn : ∀ f, (fourier (T f)).toMul = heckeFrac r hr (fourier f).toMul (fourier f).toMul) (f : F) :
    ((pattern ℓ).comp fourier) (T f) =
      patternU r (((pattern ℓ).comp fourier) f) + patternB r (((pattern ℓ).comp fourier) f) := by
  exact (congrArg (fun z : (Frac ℓ)ˣ ↦ pattern ℓ (Additive.ofMul z)) (eqn f)).trans
    (pattern_heckeFrac r hr ..)

/-- The fraction field contains every nonzero integral constant. -/
def integralConstant (a : ℤ_[ℓ]) (ha : a ≠ 0) : (Frac ℓ)ˣ :=
  seriesUnit (PowerSeries.C a) ((map_ne_zero_iff _ PowerSeries.C_injective).mpr ha)

/-- The expansion is a constant in the fraction field of the coefficient ring. -/
def IsConstantFraction (z : (Frac ℓ)ˣ) : Prop :=
  ∃ (a b : ℤ_[ℓ]) (ha : a ≠ 0) (hb : b ≠ 0),
    z = integralConstant a ha / integralConstant b hb

theorem constantRatioPattern (fourier : F →+ Additive (Frac ℓ)ˣ) (f : F)
    (h : IsConstantFraction (fourier f).toMul) : ((pattern ℓ).comp fourier) f = 0 := by
  obtain ⟨a,b,ha,hb,hz⟩ := h
  change EulerRoot.pattern ℓ (unitPart (fourier f).toMul).val = 0
  rw [hz, map_div, integralConstant, integralConstant, unitPart_constant a ha, unitPart_constant b hb, div_one]
  exact (EulerRoot.padic_root_iff_pattern_zero ℓ 1 (by simp)).mp ⟨1, by simp⟩

theorem principalZeroPattern (fourier : F →+ Additive (Frac ℓ)ˣ) (principal : F →+ Y)
    (h : ∀ f, principal f = 0 → IsConstantFraction (fourier f).toMul) (f : F)
    (hf : principal f = 0) : ((pattern ℓ).comp fourier) f = 0 :=
  constantRatioPattern fourier f (h f hf)

end OggCES.J0.LargePrime
