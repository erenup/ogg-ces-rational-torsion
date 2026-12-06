import OggCES.GammaOneHeckeFourierNorm
import OggCES.GammaOneHeckeResidues

/-! # The Hecke quotient and the geometric input to HN -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open OggCES.J0 IntegralFourier ModularCurve OggCES.J1

variable {N r ℓ : ℕ} [NeZero N] [Fact r.Prime] [Fact ℓ.Prime]

/-- κᵣ(f) = Tᵣ(f) / (f · ⟨r⟩fʳ) in the actual rational function field. -/
def quotient (good : r.Coprime N) (f : (x1FunctionField N)ˣ) : (x1FunctionField N)ˣ :=
  Units.map (GoodHecke.onFunctions good) f / (f * (translate N (ZMod.unitOfCoprime r good) f)^r)

theorem rational_scalar_pattern (ℓ N : ℕ) [Fact ℓ.Prime] (c : ℚˣ) :
    Fourier.pattern N ℓ (.ofMul (Units.map (algebraMap ℚ (x1FunctionField N)).toMonoidHom c)) = 0 := by
  let a := Units.map (Fourier.fraction N).toMonoidHom
  have eqn : a (Units.map (algebraMap ℚ (x1FunctionField N)).toMonoidHom c) =
      Units.map (algebraMap ℚ K).toMonoidHom c :=
    Units.ext (RingHom.map_rat_algebraMap (Fourier.fraction N) c.val)
  change Weierstrass.pattern ℓ (padic ℓ (.ofMul (a (Units.map (algebraMap ℚ (x1FunctionField N)).toMonoidHom c)))) = 0
  rw [eqn]
  exact PadicDisc.rational_constant_pattern ℓ 1 c

omit [NeZero N] in
/-- The order-ℓ power and rational scalar in step (3) make the entire pattern vanish. -/
theorem pattern_zero_of_scalar_power (f : (x1FunctionField N)ˣ) (c : ℚˣ) :
    Fourier.pattern N ℓ (.ofMul (Units.map (algebraMap ℚ (x1FunctionField N)).toMonoidHom c * f^ℓ)) = 0 := by
  rw [ofMul_mul,ofMul_pow,map_add,map_nsmul,rational_scalar_pattern,zero_add]
  funext i
  simp [nsmul_eq_mul]

/-- Once the quotient has zero Euler pattern, the prime-step law follows for
all r, even if r = ℓ. -/
theorem prime_step_of_zero (good : r.Coprime N) (f : (x1FunctionField N)ˣ)
    (zero : Fourier.pattern N ℓ (.ofMul (quotient good f)) = 0) :
    ∀ n > 0, Fourier.pattern N ℓ (.ofMul f) (n*r) =
      Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime r good) f)) n := by
  let P := Fourier.pattern N ℓ
  let d := translate N (ZMod.unitOfCoprime r good) f
  let t := Units.map (GoodHecke.onFunctions good) f
  have eqn : P (.ofMul t) = P (.ofMul f) + r • P (.ofMul d) := by
    change P (.ofMul (t / (f * d^r))) = 0 at zero
    rwa [ofMul_div,ofMul_mul,ofMul_pow,map_sub,map_add,map_nsmul,sub_eq_zero] at zero
  apply hecke_recurrence r (Fact.out : r.Prime).one_lt
  intro n _
  have h := congrFun ((GoodHecke.hecke_pattern good ℓ f).symm.trans eqn) n
  have times : (r • P (.ofMul d)) n = (r : ZMod ℓ) * P (.ofMul d) n := by
    change r • (P (.ofMul d) n) = _
    rw [nsmul_eq_mul]
  change (patternU r (P (.ofMul f)) + patternB r (P (.ofMul d))) n =
    (P (.ofMul f) + r • P (.ofMul d)) n at h
  simp only [Pi.add_apply,times] at h
  change patternU r (P (.ofMul f)) n + patternB r (P (.ofMul d)) n =
    P (.ofMul f) n + (r : ZMod ℓ) * P (.ofMul d) n
  exact h

theorem prime_step_of_scalar_power (good : r.Coprime N) (f h : (x1FunctionField N)ˣ) (c : ℚˣ)
    (power : quotient good f = Units.map (algebraMap ℚ (x1FunctionField N)).toMonoidHom c * h^ℓ) :
    ∀ n > 0, Fourier.pattern N ℓ (.ofMul f) (n*r) =
      Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime r good) f)) n := by
  apply prime_step_of_zero good f
  rw [power]
  exact pattern_zero_of_scalar_power h c

end OggCES.J1.HeckeRelation

