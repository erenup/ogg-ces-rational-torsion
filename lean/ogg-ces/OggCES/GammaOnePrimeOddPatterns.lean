import OggCES.GammaOnePrimeHeckeRelation
import OggCES.GammaOneOddResidueHecke

/-! # All good-prime Euler relations on X₁(p) in odd characteristic -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.GoodReduction

variable {p r ℓ : ℕ} [Fact p.Prime] [Fact r.Prime] [Fact ℓ.Prime]
local notation "F" => x1FunctionField p
local notation "ι" => rationalFunctionHom F

/-- For a good odd r, the Hecke quotient of any open-divisible rational
function is a scalar times an ℓ-th power, including the diagonal r=ℓ. -/
theorem prime_power_quotient_of_odd_residue (large : 5 ≤ p) (good : r.Coprime p) (odd : 2 < r)
    (f : Fˣ) (orders : OpenDivisible p ℓ f) :
    ∃ c : ℚˣ, ∃ h : Fˣ, quotient good f = Units.map (algebraMap ℚ F).toMonoidHom c * h^ℓ := by
  obtain ⟨D,fixed,openD⟩ := exists_divided_interior_divisor p f.ne_zero orders
  obtain ⟨B,cls,inv,ord⟩ := exists_invariant_principal p f.ne_zero
  let U : invariantPoleDivisors p := ⟨B-ℓ • D,by
    constructor
    · intro v hv
      change B.val v - (ℓ • D.val) v = 0
      rw [Finsupp.smul_apply,nsmul_eq_mul,openD v hv,ord,sub_self]
    · intro σ
      change _ • (B.val - ℓ • D.val) = B.val - ℓ • D.val
      rw [smul_sub,smul_comm,inv,fixed]⟩
  have rel : Pic0.mk U.val = -(ℓ • Pic0.mk D) := by
    change (QuotientAddGroup.mk' _) (B-ℓ • D) = _
    rw [map_sub,map_nsmul,show (QuotientAddGroup.mk' _) B = 0 from cls,zero_sub]
    rfl
  have torsion := prime_invariant_cuspidal_torsion large U
  rw [rel,isOfFinAddOrder_neg_iff] at torsion
  obtain ⟨m,mp,hz⟩ := torsion.exists_nsmul_eq_zero
  have finite : IsOfFinAddOrder (Pic0.mk D) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m*ℓ,mul_pos mp (Fact.out : ℓ.Prime).pos,(mul_smul m ℓ _).trans hz⟩
  have z := theta_prime_invariant_cusp p large good U.val.val U.property.1 U.property.2
  change theta good (B.val - ℓ • D.val) = 0 at z
  rw [map_sub,map_nsmul,sub_eq_zero] at z
  apply scalar_power_of_principal_divisor p (Fact.out : ℓ.Prime).pos _ (thetaDegreeZero good D)
    (class_theta_of_odd_residue good odd D fixed finite)
  intro v
  have e := quotient_divisor good f B.val ord v
  rw [z,Finsupp.smul_apply,nsmul_eq_mul] at e
  exact e

/-- For every odd prime ℓ, the prime step of H holds at every good r. The
only pair of primes not covered by this and the away result is (2,2). -/
theorem prime_hecke_step_odd_characteristic (large : 5 ≤ p) (odd : 2 < ℓ) (good : r.Coprime p)
    (f : Fˣ) (orders : OpenDivisible p ℓ f) :
    ∀ n > 0, Fourier.pattern p ℓ (.ofMul f) (n*r) =
      Fourier.pattern p ℓ (.ofMul (translate p (ZMod.unitOfCoprime r good) f)) n := by
  by_cases eqn : r = ℓ
  · obtain ⟨c,h,pow⟩ := prime_power_quotient_of_odd_residue large good (by omega) f orders
    exact prime_step_of_scalar_power good f h c pow
  · exact prime_hecke_step large good eqn f orders

/-- Lemma H gives one function of residues modulo sign on all indices prime to p. -/
theorem prime_residue_pattern_odd (large : 5 ≤ p) (odd : 2 < ℓ)
    (f : Fˣ) (orders : OpenDivisible p ℓ f) :
    ∃ c : ℕ → ZMod ℓ, ∀ n > 0, n.Coprime p → Fourier.pattern p ℓ (.ofMul f) n = c (Yang.representative p n) := by
  apply signed_residue_pattern ((Fact.out : p.Prime).odd_of_ne_two (by omega)) (by omega) _ f orders
  intro q prime good g hg
  let : Fact q.Prime := ⟨prime⟩
  exact prime_hecke_step_odd_characteristic large odd good g hg

/-- For ℓ≥5 distinct from the prime level, a rational modular unit matches
the entire Euler pattern of f outside multiples of p, with no remaining
good-prime or Hecke assumptions. -/
theorem prime_yang_unit_matching (large : 5 ≤ p) (big : 5 ≤ ℓ) (different : ℓ ≠ p)
    (f : Fˣ) (orders : OpenDivisible p ℓ f) :
    ∃ u : Fˣ, (∀ v : GeometricPlace p, 0 ≤ v.ord (geometricJ p) → v.ord (ι u.val) = 0) ∧
      ∀ n > 0, ¬ p ∣ n → Fourier.pattern p ℓ (.ofMul (f/u)) n = 0 := by
  obtain ⟨c,hc⟩ := prime_residue_pattern_odd large (by omega) f orders
  obtain ⟨u,unit,hu⟩ := Yang.prime_level_unit_realization large different c (Or.inl big)
  refine ⟨u,unit,?_⟩
  intro n pos away
  have cop := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr away).symm
  rw [ofMul_div,map_sub,Pi.sub_apply,hc n pos cop,hu n pos,if_neg away,sub_self]

end OggCES.J1.HeckeRelation

