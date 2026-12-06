import OggCES.GammaOneDyadicPrescribedLine
import OggCES.GammaOneDyadicVerticalPattern
import OggCES.GammaOneHeckePowerAfterSpecialization

/-! # The good-prime Fourier identity from the action on boundary divisors -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.GoodReduction.DyadicModel
variable {N r ℓ : ℕ} [NeZero N] [Fact r.Prime] [Fact ℓ.Prime]

/-- Specialization of the half-divisor gives the diagonal dyadic Fourier identity
on every level with good reduction at two and the invariant cuspidal divisor formula. -/
theorem dyadic_step_of_invariant_boundary (good : Nat.Coprime 2 N)
    (cusp : ∀ B : invariantPoleDivisors N, theta good B.val.val = 0)
    (f : (x1FunctionField N)ˣ) (orders : OpenDivisible N 2 f) :
    ∀ n>0, Fourier.pattern N 2 (.ofMul f) (n*2) =
      Fourier.pattern N 2 (.ofMul (translate N (ZMod.unitOfCoprime 2 good) f)) n := by
  obtain ⟨E,ord,stable,kill,red⟩ := hecke_divided_divisor_of_cusp_action (by decide : 0 < 2) good cusp f orders
  by_cases zero : Pic0.mk E = 0
  · obtain ⟨a,h,power⟩ := scalar_power_of_principal_divisor N (by decide : 0 < 2) _ E zero (fun v ↦ (ord v).symm)
    exact prime_step_of_scalar_power good f h a power
  · obtain ⟨A,_,lies,_⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨2,Nat.prime_two⟩
    have fixed (σ : GaloisGroup) : σ • Pic0.mk E = Pic0.mk E := by
      change arithmeticGalois (x1FunctionField N) σ • Pic0.mk E = Pic0.mk E
      rw [SemilinearAut.pic0_smul_mk]
      exact congrArg Pic0.mk (Subtype.ext (stable σ))
    obtain ⟨a,h,w,_,eqn⟩ := vertical_congruence_of_specializing_divisor N
      (Nat.prime_two.coprime_iff_not_dvd.mp good) A lies E fixed zero kill (red A lies) (quotient good f) ord
    exact prime_step_of_zero good f (dyadic_square_of_vertical_twist _ (fun v _ ↦ ⟨E.val v,ord v⟩) a h w eqn).2

/-- Lemma H at every good prime, including r = ℓ, once Θ annihilates
the rational cuspidal divisors at that level and prime. -/
theorem hecke_step_of_invariant_boundary (good : r.Coprime N)
    (cusp : ∀ B : invariantPoleDivisors N, theta good B.val.val = 0)
    (f : (x1FunctionField N)ˣ) (orders : OpenDivisible N ℓ f) :
    ∀ n>0, Fourier.pattern N ℓ (.ofMul f) (n*r) =
      Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime r good) f)) n := by
  by_cases other : r ≠ ℓ ∨ 2 < ℓ
  · obtain ⟨a,h,power⟩ := hecke_power_of_specializing_divisor good other cusp f orders
    exact prime_step_of_scalar_power good f h a power
  · have hr : r = 2 := by have := (Fact.out : ℓ.Prime).two_le; omega
    have hl : ℓ = 2 := by omega
    subst r
    subst ℓ
    exact dyadic_step_of_invariant_boundary good cusp f orders

end OggCES.J1.HeckeRelation

