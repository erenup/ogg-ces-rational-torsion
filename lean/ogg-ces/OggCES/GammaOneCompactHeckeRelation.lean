import OggCES.GammaOneHeckeTheta
import OggCES.GammaOneCompactKummer

/-! # The prime-to-r Hecke relation from the compact divisor on X₁(N) -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal

local notation "C" => AlgebraicClosure ℚ
variable {N r ℓ : ℕ} [NeZero N] [Fact r.Prime] [Fact ℓ.Prime]
local notation "E" => x1FunctionFieldBar N
local notation "F" => x1FunctionField N
local notation "ι" => rationalFunctionHom F

/-- When the whole divisor, including the cusps, is divisible by ℓ, the
Hecke quotient is a rational scalar times an ℓ-th power for every good r≠ℓ. -/
theorem quotient_power_of_compact_orders (good : r.Coprime N) (diff : r ≠ ℓ) (f : Fˣ)
    (orders : ∀ v : GeometricPlace N, (ℓ:ℤ) ∣ v.ord (ι f.val)) :
    ∃ c : ℚˣ, ∃ h : Fˣ, quotient good f = Units.map (algebraMap ℚ F).toMonoidHom c * h^ℓ := by
  have prime := (Fact.out : ℓ.Prime)
  obtain ⟨D,fixed,killed,mult⟩ := divide_compact_divisor N ℓ prime.pos f orders
  have eqn (v : GeometricPlace N) : (ℓ • D.val) v = v.ord (ι f.val) := by
    simpa only [Finsupp.smul_apply,nsmul_eq_mul] using mult v
  have away : ¬ r ∣ ℓ := fun h ↦ diff ((Nat.prime_dvd_prime_iff_eq Fact.out prime).mp h)
  apply scalar_power_of_principal_divisor N prime.pos _ (thetaDegreeZero good D)
    (class_theta_eq_zero good D fixed away killed)
  intro v
  have h := quotient_divisor good f (ℓ • D.val) eqn v
  rw [map_nsmul,Finsupp.smul_apply,nsmul_eq_mul] at h
  exact h

/-- An unconditional prime step of HN on the complete-divisor subgroup. -/
theorem prime_step_of_compact_orders (good : r.Coprime N) (diff : r ≠ ℓ) (f : Fˣ)
    (orders : ∀ v : GeometricPlace N, (ℓ:ℤ) ∣ v.ord (ι f.val)) :
    ∀ n > 0, Fourier.pattern N ℓ (.ofMul f) (n*r) =
      Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime r good) f)) n := by
  obtain ⟨c,h,power⟩ := quotient_power_of_compact_orders good diff f orders
  exact prime_step_of_scalar_power good f h c power

private theorem theta_principal_of_torsion (good : r.Coprime N) (diff : r ≠ ℓ)
    (D : GeometricDegreeZero N) (fixed : ∀ σ : GaloisGroup, arithmeticGalois F σ • D.val = D.val)
    (torsion : IsOfFinAddOrder (Pic0.mk D)) (kill : ℓ • Pic0.mk (thetaDegreeZero good D) = 0) :
    Pic0.mk (thetaDegreeZero good D) = 0 := by
  obtain ⟨k,m,away,em⟩ := Nat.exists_eq_pow_mul_and_not_dvd (addOrderOf_pos_iff.mpr torsion).ne'
    r (Fact.out : r.Prime).ne_one
  have fixed' (σ : GaloisGroup) : arithmeticGalois F σ • (r^k • D).val = (r^k • D).val := by
    change _ • (r^k • D.val) = r^k • D.val
    rw [smul_comm,fixed]
  have killed : m • Pic0.mk (r^k • D) = 0 := by
    change m • ((QuotientAddGroup.mk' _) (r^k • D)) = 0
    rw [map_nsmul,← mul_smul,Nat.mul_comm,← em]
    exact addOrderOf_nsmul_eq_zero (Pic0.mk D)
  have hk := class_theta_eq_zero good (r^k • D) fixed' away killed
  change (QuotientAddGroup.mk' _) (thetaDegreeZero good (r^k • D)) = 0 at hk
  rw [map_nsmul,map_nsmul] at hk
  have gcd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk)
  have cop : ℓ.Coprime (r^k) := ((Nat.coprime_primes Fact.out Fact.out).mpr diff.symm).pow_right k
  rw [cop.gcd_eq_one] at gcd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one gcd)

/-- For the usual open-divisor condition and r≠ℓ, the two geometric facts
needed at the boundary are Manin–Drinfeld and the Hecke formula on invariant
cuspidal divisors. All remaining steps take place on the actual curve. -/
theorem quotient_power_of_cusp_action (good : r.Coprime N) (diff : r ≠ ℓ)
    (manin : ∀ B : invariantPoleDivisors N, IsOfFinAddOrder (Pic0.mk B.val))
    (cusp : ∀ B : invariantPoleDivisors N, theta good B.val.val = 0)
    (f : Fˣ) (orders : OpenDivisible N ℓ f) :
    ∃ c : ℚˣ, ∃ h : Fˣ, quotient good f = Units.map (algebraMap ℚ F).toMonoidHom c * h^ℓ := by
  have prime := (Fact.out : ℓ.Prime)
  obtain ⟨D,fixed,openD⟩ := exists_divided_interior_divisor N f.ne_zero orders
  obtain ⟨B,cls,inv,ord⟩ := exists_invariant_principal N f.ne_zero
  let U : invariantPoleDivisors N := ⟨B-ℓ • D,by
    constructor
    · intro v hv
      change B.val v - (ℓ • D.val) v = 0
      rw [Finsupp.smul_apply,nsmul_eq_mul,openD v hv,ord,sub_self]
    · intro σ
      change _ • (B.val - ℓ • D.val) = B.val - ℓ • D.val
      rw [smul_sub,smul_comm,inv,fixed]⟩
  have cU : Pic0.mk U.val = -(ℓ • Pic0.mk D) := by
    change (QuotientAddGroup.mk' _) (B-ℓ • D) = _
    rw [map_sub,map_nsmul,show (QuotientAddGroup.mk' _) B = 0 from cls,zero_sub]
    rfl
  have tor : IsOfFinAddOrder (Pic0.mk D) := by
    obtain ⟨a,apos,ha⟩ := (manin U).exists_nsmul_eq_zero
    have negation : a • (-(ℓ • Pic0.mk D)) = -(a • (ℓ • Pic0.mk D)) :=
      (DistribSMul.toAddMonoidHom (JOne N) a).map_neg _
    have hz : -(a • (ℓ • Pic0.mk D)) = 0 := negation.symm.trans ((congrArg (a • ·) cU).symm.trans ha)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨a*ℓ,mul_pos apos prime.pos,(mul_smul a ℓ (Pic0.mk D)).trans (neg_eq_zero.mp hz)⟩
  have e := cusp U
  change theta good (B.val - ℓ • D.val) = 0 at e
  rw [map_sub,map_nsmul,sub_eq_zero] at e
  have eqn (v : GeometricPlace N) :
      (ℓ:ℤ) * (thetaDegreeZero good D).val v = v.ord (ι (quotient good f).val) := by
    have h := quotient_divisor good f B.val ord v
    rw [e,Finsupp.smul_apply,nsmul_eq_mul] at h
    exact h
  obtain ⟨K,hK,_,ordK⟩ := exists_invariant_principal N (quotient good f).ne_zero
  have mult : ℓ • thetaDegreeZero good D = K := by
    apply Subtype.ext
    ext v
    change (ℓ • (thetaDegreeZero good D).val) v = K.val v
    rw [Finsupp.smul_apply,nsmul_eq_mul,eqn,ordK]
  have killed : ℓ • Pic0.mk (thetaDegreeZero good D) = 0 := by
    change ℓ • ((QuotientAddGroup.mk' _) _) = 0
    rw [← map_nsmul,mult]
    exact hK
  exact scalar_power_of_principal_divisor N prime.pos _ _ (theta_principal_of_torsion good diff D fixed tor killed) eqn

theorem prime_step_of_cusp_action (good : r.Coprime N) (diff : r ≠ ℓ)
    (manin : ∀ B : invariantPoleDivisors N, IsOfFinAddOrder (Pic0.mk B.val))
    (cusp : ∀ B : invariantPoleDivisors N, theta good B.val.val = 0)
    (f : Fˣ) (orders : OpenDivisible N ℓ f) :
    ∀ n > 0, Fourier.pattern N ℓ (.ofMul f) (n*r) =
      Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime r good) f)) n := by
  obtain ⟨c,h,power⟩ := quotient_power_of_cusp_action good diff manin cusp f orders
  exact prime_step_of_scalar_power good f h c power

end OggCES.J1.HeckeRelation

