import OggCES.GammaOneOpenUnitPullback
import OggCES.GammaOneHeckeResidues
import OggCES.UpstreamModularDegeneracy
import OggCES.FractionNorm

/-! # Open divisibility and Euler exponents under rational dilation on X₁ -/

noncomputable section
namespace OggCES.J1.Dilation

open ModularCurve AlgebraicCurve OggCES.J1.Cuspidal OggCES.J1.HeckeRelation
open OggCES.J0 IntegralFourier FourierDivisor LargePrime

/-- Geometric pullback preserves divisibility of the divisor away from the
cusps, including at a prime dividing the lower level. -/
theorem dilationPull_open_divisible {p N n : ℕ} [Fact p.Prime] [NeZero N] [NeZero (p*N)]
    (f : (x1FunctionField N)ˣ) (div : OpenDivisible N n f) :
    OpenDivisible (p*N) n (Units.map (dilationPull (Fact.out : p.Prime).pos).toMonoidHom f) := by
  intro w hw
  let C := AlgebraicClosure ℚ
  let h : N*p ∣ p*N := (Nat.mul_comm N p) ▸ dvd_refl _
  let β := x1LevelSubstBar C p h
  have integ : β.toRingHom.IsIntegral := by
    let _ := algebraAlong β
    let _ : Module.Finite ↥(x1FunctionFieldBar N) ↥(x1FunctionFieldBar (p*N)) := finiteAlong_prime_substitution C h
    exact fun x ↦ IsIntegral.of_finite _ x
  have compat : β (rationalFunctionHom (x1FunctionField N) f.val) =
      rationalFunctionHom (x1FunctionField (p*N)) (dilationPull (Fact.out : p.Prime).pos f.val) :=
    Subtype.ext (x1LevelSubstBar_dilationPull C f.val)
  change (n : ℤ) ∣ w.ord (rationalFunctionHom _ (dilationPull _ f.val))
  rw [← compat,w.ord_restrictAlong β integ]
  exact dvd_mul_of_dvd_right (div _ ((geometric_open_substitution_iff h w integ).mpr hw)) _

/-- The q ↦ qʳ pullback takes the pattern at n to the old value at n/r
when r divides n, and to zero otherwise. -/
theorem dilationPull_pattern {r N ℓ : ℕ} [NeZero r] [NeZero N] [NeZero (r*N)] [Fact ℓ.Prime]
    (hr : 0<r) (f : (x1FunctionField N)ˣ) :
    Fourier.pattern (r*N) ℓ (.ofMul (Units.map (dilationPull hr).toMonoidHom f)) =
      patternB r (Fourier.pattern N ℓ (.ofMul f)) := by
  have frac : Fourier.fraction (r*N) (dilationPull hr f.val) = substitute r hr.ne' (Fourier.fraction N f.val) := by
    apply (JFourier.asLaurent ℚ).injective
    rw [Fourier.fraction_spec,dilationPull_qExpand,← UpstreamModular.qExpand_asLaurent,Fourier.fraction_spec]
  let x := (padic ℓ) (.ofMul (Units.map (Fourier.fraction N).toMonoidHom f))
  let y := (padic ℓ) (.ofMul (Units.map (Fourier.fraction (r*N)).toMonoidHom
    (Units.map (dilationPull hr).toMonoidHom f)))
  have eqn : y.toMul = Units.map (Weierstrass.expandFrac ℓ r hr.ne').toMonoidHom x.toMul := by
    apply Units.ext
    change specialize ℤ_[ℓ] (Fourier.fraction (r*N) (dilationPull hr f.val)) = _
    rw [frac]
    exact specialize_substitute ℓ r hr.ne' _
  change EulerRoot.pattern ℓ (Weierstrass.unitPart y.toMul).val = _
  rw [eqn,Weierstrass.unitPart_expand]
  exact EulerRoot.pattern_expand ℓ r hr.ne' _ (Weierstrass.constant_unitPart x.toMul)

end OggCES.J1.Dilation

