import OggCES.GammaOnePrimeResidueSum
import OggCES.GammaOneSupportedUnitFactor
import OggCES.GammaOnePrimeOddPatterns
import OggCES.GammaOnePrimeRationalCuspidal

/-! # Prime-level factorization and rational cuspidal torsion in odd characteristic -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.HeckeRelation OggCES.J1.PrincipalCharacter

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
local notation "F" => x1FunctionField p
local notation "I" => rationalFunctionHom F

/-- Matching the signed residues is sufficient at every prime ℓ distinct
from p. The sum condition for the two exceptional primes follows from the
geometric order of the corrected radicand. -/
theorem prime_factorization_of_residue_patterns (large : 5 ≤ p) (different : ℓ ≠ p)
    (patterns : ∀ f : Fˣ, OpenDivisible p ℓ f → ∃ c : ℕ → ZMod ℓ,
      ∀ n>0, ¬p ∣ n → Fourier.pattern p ℓ (.ofMul f) n = c (Yang.representative p n)) :
    AffineUnitFactorization p ℓ := by
  intro f hf ord
  let F' : Fˣ := Units.mk0 f hf
  obtain ⟨c,vals⟩ := patterns F' ord
  have allowed : 5 ≤ ℓ ∨ ∑ i ∈ indices p, c i = 0 := by
    by_cases big : 5 ≤ ℓ
    · exact Or.inl big
    have lp := (Fact.out : ℓ.Prime)
    have four : ℓ ≠ 4 := fun e ↦ (by decide : ¬ Nat.Prime 4) (e ▸ lp)
    exact Or.inr (Yang.prime_residue_sum_zero large (by have := lp.two_le; omega) F' ord c vals)
  obtain ⟨u,unit,upat⟩ := Yang.prime_level_unit_realization large different c allowed
  let Q := F'/u
  have quotient : Q.val = f/u.val := (Units.val_div_eq_div_val F' u).trans (by rw [show F'.val = f from Units.val_mk0 hf])
  have quo (w : GeometricPlace p) : w.ord (I Q.val) = w.ord (I f) - w.ord (I u.val) := by
    change Yang.geometricOrderHom w (.ofMul (F'/u)) = _
    rw [ofMul_div,map_sub]; rfl
  have qo : OpenDivisible p ℓ Q := fun w hw ↦ by rw [quo,unit w hw,sub_zero]; exact ord w hw
  have off (j : ℕ) (pos : 0<j) (away : ¬p ∣ j) : Fourier.pattern p ℓ (.ofMul Q) j = 0 := by
    change Fourier.pattern p ℓ (.ofMul (F'/u)) j = 0
    rw [ofMul_div,map_sub,Pi.sub_apply,vals j pos away,upat j pos,if_neg away,sub_self]
  obtain ⟨v,uv,i,_,b,hb,h,fac⟩ := prime_supported_unit_factor large different Q qo off
  let B : Fˣ := Units.mk0 (b:F) (Rat.cast_ne_zero.mpr hb)
  let W := u * B * v^i
  refine ⟨W.val,h.val,W.ne_zero,h.ne_zero,?_,?_⟩
  · have eqn : f = u.val * Q.val := by rw [quotient,mul_div_cancel₀ f u.ne_zero]
    rw [eqn, fac]
    change _ = (u.val*(b:F)*v.val^i)*h.val^ℓ
    ring
  · intro w hw
    have co : w.ord (I (b:F)) = 0 := by
      rw [map_ratCast,← map_ratCast (algebraMap (AlgebraicClosure ℚ) ↥(x1FunctionFieldBar p)) b]
      exact ConstantReduction.ord_algebraMap w (by exact_mod_cast hb)
    change Yang.geometricOrderHom w (.ofMul (u*B*v^i)) = 0
    rw [ofMul_mul,ofMul_mul,ofMul_pow,map_add,map_add,map_nsmul]
    change w.ord (I u.val)+w.ord (I (b:F))+i • w.ord (I v.val)=0
    rw [unit w hw,co,uv w hw,smul_zero,add_zero,add_zero]

/-- Theorem C(iv) at level p for all odd primes ℓ different from p. -/
theorem prime_affine_factorization_odd (large : 5 ≤ p) (odd : 2 < ℓ) (different : ℓ ≠ p) :
    AffineUnitFactorization p ℓ := by
  apply prime_factorization_of_residue_patterns large different
  intro f ord
  obtain ⟨c,vals⟩ := prime_residue_pattern_odd large odd f ord
  exact ⟨c,fun n pos away ↦ vals n pos ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr away).symm⟩

/-- Theorems B and B′ at prime level, including the 3-primary part. -/
theorem prime_odd_primary_rational_cusp_differences (large : 5 ≤ p) (odd : 2 < ℓ) (different : ℓ ≠ p) :
    let P := AddCommGroup.primaryComponent (rationalJOne p) ℓ
    AddCommGroup.torsion (rationalJOne p) ⊓ P = rationalCuspDifferences p ⊓ P := by
  have eqn := theoremBPrime_of_affine_factorization p (Fact.out : ℓ.Prime).pos
    (prime_affine_factorization_odd large odd different)
  simpa only [rationalCuspidalClasses_eq_differences_prime (p := p) large] using eqn

end OggCES.J1.Cuspidal
