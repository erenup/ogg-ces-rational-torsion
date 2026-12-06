import OggCES.GammaOneDyadicHeckeHalfDivisor
import OggCES.GammaOneRationalPrimaryReduction

/-! # Principal Hecke quotients from the specialization of their divided divisors -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J1.Cuspidal OggCES.J1.GoodReduction
variable {N r ℓ : ℕ} [NeZero N] [Fact r.Prime] [Fact ℓ.Prime]

/-- A rational ℓ-torsion divisor class which specializes to zero at a good prime
is trivial whenever the prime differs from ℓ or ℓ is odd. -/
theorem specializing_class_eq_zero (good : r.Coprime N) (nonDyadic : r ≠ ℓ ∨ 2 < ℓ)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (lies : A.LiesOverPrime r)
    (E : GeometricDegreeZero N) (fixed : ∀ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • E.val = E.val)
    (kill : ℓ • Pic0.mk E = 0) (red : reductionQExpModL A (Gamma1 N) (Pic0.mk E) = 0) : Pic0.mk E = 0 := by
  have pr := (Fact.out : r.Prime)
  have pl := (Fact.out : ℓ.Prime)
  have ng := pr.coprime_iff_not_dvd.mp good
  have compare := red.trans (map_zero (reductionQExpModL A (Gamma1 N))).symm
  rcases nonDyadic with ne | odd
  · have disjoint := (Nat.coprime_primes pr pl).mpr ne
    exact reduction_injective ng A lies (pr.coprime_iff_not_dvd.mp disjoint) _ 0 kill (nsmul_zero _) compare
  · let x : rationalJOne N := ⟨Pic0.mk E,fun σ ↦ by
      change arithmeticGalois (x1FunctionField N) σ • Pic0.mk E = Pic0.mk E
      rw [SemilinearAut.pic0_smul_mk]
      exact congrArg Pic0.mk (Subtype.ext (fixed σ))⟩
    exact congrArg Subtype.val (rational_primary_reduction_injective ng A lies pl odd x 0
      ⟨1,by simpa only [pow_one] using kill⟩ ⟨1,nsmul_zero _⟩ compare)

/-- Away from the double-dyadic case, the cusp formula alone implies that the
Hecke quotient is a rational scalar times an ℓ-th power. The torsion point used
in the reduction argument is the class of the divided Hecke divisor itself. -/
theorem hecke_power_of_specializing_divisor (good : r.Coprime N) (nonDyadic : r ≠ ℓ ∨ 2 < ℓ)
    (cusp : ∀ B : invariantPoleDivisors N, theta good B.val.val = 0)
    (f : (x1FunctionField N)ˣ) (orders : OpenDivisible N ℓ f) :
    ∃ a : ℚˣ, ∃ h : (x1FunctionField N)ˣ,
      quotient good f = Units.map (algebraMap ℚ (x1FunctionField N)).toMonoidHom a * h^ℓ := by
  obtain ⟨E,ord,fixed,kill,red⟩ := hecke_divided_divisor_of_cusp_action (Fact.out : ℓ.Prime).pos good cusp f orders
  obtain ⟨A,_,lies,_⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨r,Fact.out⟩
  apply scalar_power_of_principal_divisor N (Fact.out : ℓ.Prime).pos _ E
    (specializing_class_eq_zero good nonDyadic A lies E fixed kill (red A lies))
  exact fun v ↦ (ord v).symm

end OggCES.J1.HeckeRelation

