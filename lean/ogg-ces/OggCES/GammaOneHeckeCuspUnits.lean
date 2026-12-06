import OggCES.GammaOneHeckeCuspDivisors
import OggCES.GammaOneCompactHeckeRelation

/-! # The Hecke quotient for modular units supported on the rational diamond orbit -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.GoodHecke

variable {N r ℓ : ℕ} [NeZero N] [Fact r.Prime] [Fact ℓ.Prime]
local notation "F" => x1FunctionField N
local notation "ι" => rationalFunctionHom F

/-- For a rational modular unit whose divisor is supported on the diamond orbit of infinity,
the entire Hecke quotient is a rational constant. -/
theorem quotient_scalar_of_diamond_unit (good : r.Coprime N) (f : Fˣ)
    (support : ∀ w : GeometricPlace N, w.ord (ι f.val) ≠ 0 →
      ∃ d : (ZMod N)ˣ, w = Diamond.pointAction N d • infinityPlace N) :
    ∃ c : ℚˣ, quotient good f = Units.map (algebraMap ℚ F).toMonoidHom c := by
  obtain ⟨B,_,_,ord⟩ := exists_invariant_principal N f.ne_zero
  have z : theta good B.val = 0 := theta_zero_of_diamond_infinity_support good B.val (fun w hw ↦
    support w ((ord w) ▸ (Finsupp.mem_support_iff.mp hw)))
  have orders (w : GeometricPlace N) : w.ord (ι (quotient good f).val) = w.ord (ι (1 : Fˣ).val) := by
    rw [← quotient_divisor good f B.val ord,z]
    change (0:ℤ) = w.ord (ι 1)
    rw [map_one,w.ord_one]
  obtain ⟨c,hc⟩ := equal_orders_rational_ratio N (quotient good f) 1 orders
  exact ⟨c,hc.trans (mul_one _)⟩

/-- The HN prime step for this group of modular units includes the diagonal r=ℓ and r=ℓ=2. -/
theorem prime_step_of_diamond_unit (good : r.Coprime N) (f : Fˣ)
    (support : ∀ w : GeometricPlace N, w.ord (ι f.val) ≠ 0 →
      ∃ d : (ZMod N)ˣ, w = Diamond.pointAction N d • infinityPlace N) :
    ∀ n > 0, Fourier.pattern N ℓ (.ofMul f) (n*r) =
      Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime r good) f)) n := by
  obtain ⟨c,hc⟩ := quotient_scalar_of_diamond_unit good f support
  exact prime_step_of_zero good f (by rw [hc,rational_scalar_pattern])

/-- Multiplying by one of these units allows arbitrary orders on that orbit in the
compact-divisibility prime step, when the remaining factor has compact ℓ-divisible divisor. -/
theorem prime_step_of_diamond_unit_mul (good : r.Coprime N) (different : r ≠ ℓ) (u g : Fˣ)
    (support : ∀ w : GeometricPlace N, w.ord (ι u.val) ≠ 0 →
      ∃ d : (ZMod N)ˣ, w = Diamond.pointAction N d • infinityPlace N)
    (orders : ∀ v : GeometricPlace N, (ℓ : ℤ) ∣ v.ord (ι g.val)) :
    ∀ n > 0, Fourier.pattern N ℓ (.ofMul (u*g)) (n*r) =
      Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime r good) (u*g))) n := by
  intro n hn
  rw [map_mul (translate N (ZMod.unitOfCoprime r good)) u g,ofMul_mul,ofMul_mul,
    map_add (Fourier.pattern N ℓ),map_add (Fourier.pattern N ℓ),Pi.add_apply,Pi.add_apply,
    prime_step_of_diamond_unit good u support n hn,prime_step_of_compact_orders good different g orders n hn]

end OggCES.J1.HeckeRelation

