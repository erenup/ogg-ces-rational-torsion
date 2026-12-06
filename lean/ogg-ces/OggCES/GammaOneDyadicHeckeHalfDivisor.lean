import OggCES.GammaOnePrimeHeckeRelation
import OggCES.GammaOneSpecialFibreRelation

/-! # The specializing half-divisor of the dyadic Hecke quotient on X₁(p) -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J1.Cuspidal OggCES.J1.GoodReduction

variable {N p r : ℕ} [NeZero N] [Fact p.Prime] [Fact r.Prime]
local notation "G" => arithmeticGalois
local notation "K" => AlgebraicClosure ℚ

set_option maxHeartbeats 2000000 in
/-- The class of the Hecke difference of a Galois-invariant divisor
specializes to zero at every good prime, including two. -/
theorem reduction_class_theta (good : r.Coprime N) (A : ValuationSubring K) (lies : A.LiesOverPrime r)
    (D : GeometricDegreeZero N) (fixed : ∀ σ : GaloisGroup, G (x1FunctionField N) σ • D.val = D.val) :
    reductionQExpModL A (Gamma1 N) (Pic0.mk (thetaDegreeZero good D)) = 0 := by
  let t := Diamond.pointAction N (ZMod.unitOfCoprime r good)
  let P := Pic0.mk D
  have rat (σ : GaloisGroup) : G (x1FunctionField N) σ • P = P := by
    rw [show P = Pic0.mk D from rfl,SemilinearAut.pic0_smul_mk]
    exact congrArg Pic0.mk (Subtype.ext (fixed σ))
  let Q : rationalJOne N := ⟨t⁻¹ • P,fun σ ↦ by
    change G (x1FunctionField N) σ • (t⁻¹ • P) = t⁻¹ • P
    rw [← mul_smul,(Diamond.galois_commutes N σ _).inv_right.eq,mul_smul,rat]⟩
  let ρ : JOne N →+ _ := reductionQExpModL A (Gamma1 N)
  have hecke := reduction_hecke_rational good A lies Q
  change ρ (heckeOperatorOneBar N ⟨r,Fact.out⟩ (t⁻¹ • P)) = ρ (t • (t⁻¹ • P) + r • (t⁻¹ • P)) at hecke
  rw [smul_inv_smul] at hecke
  rw [map_add ρ] at hecke
  refine (congrArg ρ (class_theta good D)).trans ?_
  change ρ (heckeOperatorOneBar N ⟨r,Fact.out⟩ (t⁻¹ • P) - P - r • (t⁻¹ • P)) = 0
  rw [map_sub ρ,map_sub ρ,hecke]
  abel

/-- If Θ annihilates the invariant cuspidal divisors, the compact divisor of
the Hecke quotient has a rationally invariant ℓ-th part whose class reduces
to zero at every place above r. -/
theorem hecke_divided_divisor_of_cusp_action {ℓ : ℕ} (pos : 0 < ℓ) (good : r.Coprime N)
    (cusp : ∀ B : invariantPoleDivisors N, theta good B.val.val = 0)
    (f : (x1FunctionField N)ˣ) (orders : OpenDivisible N ℓ f) :
    ∃ E : GeometricDegreeZero N,
      (∀ w : GeometricPlace N, w.ord (rationalFunctionHom (x1FunctionField N) (quotient good f).val) =
        (ℓ:ℤ) * E.val w) ∧
      (∀ σ : GaloisGroup, G (x1FunctionField N) σ • E.val = E.val) ∧
      ℓ • Pic0.mk E = 0 ∧
      ∀ A : ValuationSubring K, A.LiesOverPrime r → reductionQExpModL A (Gamma1 N) (Pic0.mk E) = 0 := by
  obtain ⟨D,fixed,openD⟩ := exists_divided_interior_divisor N f.ne_zero orders
  obtain ⟨B,_,inv,ord⟩ := exists_invariant_principal N f.ne_zero
  let U : invariantPoleDivisors N := ⟨B-ℓ • D,by
    constructor
    · intro w hw
      change B.val w - (ℓ • D.val) w = 0
      rw [Finsupp.smul_apply,nsmul_eq_mul,openD w hw,ord,sub_self]
    · intro σ
      change _ • (B.val - ℓ • D.val) = B.val - ℓ • D.val
      rw [smul_sub,smul_comm,inv,fixed]⟩
  have he := cusp U
  change theta good (B.val - ℓ • D.val) = 0 at he
  rw [map_sub,map_nsmul,sub_eq_zero] at he
  let E := thetaDegreeZero good D
  let κ := quotient good f
  have atPlace (w : GeometricPlace N) : w.ord (rationalFunctionHom (x1FunctionField N) κ.val) = (ℓ:ℤ)*E.val w := by
    have e := quotient_divisor good f B.val ord w
    rw [he,Finsupp.smul_apply,nsmul_eq_mul] at e
    exact e.symm
  obtain ⟨V,principal,stable,orderV⟩ := exists_invariant_principal N κ.ne_zero
  have multiple : ℓ • E = V := by
    apply Subtype.ext
    ext w
    change (ℓ • E.val) w = V.val w
    rw [Finsupp.smul_apply,nsmul_eq_mul,orderV,atPlace]
  refine ⟨E,atPlace,?_,?_,fun A hA ↦ reduction_class_theta good A hA D fixed⟩
  · intro σ
    have same := stable σ
    rw [← multiple] at same
    change G (x1FunctionField N) σ • (ℓ • E.val) = ℓ • E.val at same
    rw [smul_comm] at same
    ext w
    have h := DFunLike.congr_fun same w
    simp only [Finsupp.smul_apply,nsmul_eq_mul] at h
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr pos.ne') h
  · change ℓ • (QuotientAddGroup.mk' _) E = 0
    rw [← map_nsmul,multiple]
    exact principal

/-- If the original open divisor is even, the compact divisor of κ₂(f)
is exactly 2E. The divisor E is Galois-invariant, its class is killed by two,
and this class specializes to zero at every place over two. -/
theorem prime_dyadic_hecke_half_divisor (large : 5 ≤ p) (good : Nat.Coprime 2 p)
    (f : (x1FunctionField p)ˣ) (orders : OpenDivisible p 2 f) :
    ∃ E : GeometricDegreeZero p,
      (∀ w : GeometricPlace p, w.ord (rationalFunctionHom (x1FunctionField p) (quotient good f).val) =
        2 * E.val w) ∧
      (∀ σ : GaloisGroup, G (x1FunctionField p) σ • E.val = E.val) ∧
      (2:ℕ) • Pic0.mk E = 0 ∧
      ∀ A : ValuationSubring K, A.LiesOverPrime 2 → reductionQExpModL A (Gamma1 p) (Pic0.mk E) = 0 := by
  exact hecke_divided_divisor_of_cusp_action (by decide) good
    (fun U ↦ theta_prime_invariant_cusp p large good U.val.val U.property.1 U.property.2) f orders

end OggCES.J1.HeckeRelation
