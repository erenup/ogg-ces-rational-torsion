import OggCES.GammaOneDyadicHeckeHalfDivisor
import OggCES.GammaOneBadPlaceClearing
import OggCES.GammaOneYangIndependence
import OggCES.DyadicPreparedUnitSquare

/-! # From vertical square classes to the dyadic Hecke relation on X₁ -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J0 OggCES.J1.Cuspidal

variable {N : ℕ} [NeZero N]
local notation "F" => x1FunctionField N
local notation "I" => rationalFunctionHom F

set_option maxHeartbeats 2000000 in
/-- A single congruence modulo four in the vertical Fourier valuation ring
gives a square normalized unit on the original width-one disc. Rational
scalar twists and rational square factors are allowed. -/
theorem dyadic_square_of_vertical_twist (κ : Fˣ) (even : OpenDivisible N 2 κ)
    (c : ℚˣ) (h : Fˣ) (w : DyadicFourier.localRing)
    (congruent : (localFourierUnit N 2
      (Units.map (algebraMap ℚ F).toMonoidHom c * κ / h^2)).val =
        1+4*algebraMap DyadicFourier.localRing (Weierstrass.Frac 2) w) :
    (∃ H : Weierstrass.Series 2, PowerSeries.constantCoeff H = 1 ∧
      H^2 = (Weierstrass.unitPart (localFourierUnit N 2 κ)).val) ∧
      Fourier.pattern N 2 (.ofMul κ) = 0 := by
  let a := Units.map (algebraMap ℚ F).toMonoidHom c
  let z := a*κ/h^2
  have orders : OpenDivisible N 2 z := by
    intro v hv
    obtain ⟨b,hb⟩ := even v hv
    have co : v.ord (I a.val)=0 := by
      change v.ord (I (c.val : F)) = 0
      rw [map_ratCast,← map_ratCast (algebraMap (AlgebraicClosure ℚ) ↥(x1FunctionFieldBar N)) c.val]
      exact ConstantReduction.ord_algebraMap v (by exact_mod_cast c.ne_zero)
    let o : Additive Fˣ →+ ℤ := Yang.geometricOrderHom (N := N) v
    have ha : o (.ofMul a) = 0 := co
    have hκ : o (.ofMul κ) = 2*b := hb
    have hz : o (.ofMul z) = 2*(b-o (.ofMul h)) := by
      dsimp only [z]
      rw [ofMul_div,ofMul_mul,ofMul_pow,map_sub,map_add,map_nsmul,ha,hκ,zero_add,two_nsmul]
      ring
    exact ⟨b-o (.ofMul h),hz⟩
  obtain ⟨pair⟩ := radical_pair_at_each_prime N 2 z (n:=2) (by decide) orders
  have zero : Fourier.pattern N 2 (.ofMul z) = 0 :=
    (DyadicFourier.unit_square_of_radical_pair_and_congruence (localFourierUnit N 2 z) pair w congruent).2
  have pat : Fourier.pattern N 2 (.ofMul κ) = 0 := by
    change Fourier.pattern N 2 (.ofMul (a*κ/h^2)) = 0 at zero
    rw [ofMul_div,ofMul_mul,ofMul_pow,map_sub,map_add,map_nsmul,rational_scalar_pattern,zero_add] at zero
    funext i
    have e := congrFun zero i
    simpa [nsmul_eq_mul,show (2:ZMod 2) = 0 by decide] using e
  exact ⟨(EulerRoot.padic_root_iff_pattern_zero 2 _ (Weierstrass.constant_unitPart _)).mpr pat,pat⟩

/-- For a prime level, only a nonzero specializing half-divisor class
requires a vertical square-class calculation to prove the remaining Hecke step. -/
theorem prime_dyadic_step_of_vertical_descent {p : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    (good : Nat.Coprime 2 p) (f : (x1FunctionField p)ˣ) (ord : OpenDivisible p 2 f)
    (vertical : ∀ E : GeometricDegreeZero p,
      (∀ v : GeometricPlace p, v.ord (rationalFunctionHom (x1FunctionField p) (quotient good f).val) = 2*E.val v) →
      (∀ σ : GaloisGroup, arithmeticGalois (x1FunctionField p) σ • E.val = E.val) →
      (2:ℕ) • Pic0.mk E = 0 →
      (∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime 2 →
        reductionQExpModL A (CongruenceSubgroup.Gamma1 p) (Pic0.mk E) = 0) →
      Pic0.mk E ≠ 0 → ∃ (c : ℚˣ) (h : (x1FunctionField p)ˣ) (w : DyadicFourier.localRing),
        (localFourierUnit p 2 (Units.map (algebraMap ℚ (x1FunctionField p)).toMonoidHom c *
          quotient good f / h^2)).val = 1+4*algebraMap DyadicFourier.localRing (Weierstrass.Frac 2) w) :
    ∀ n>0, Fourier.pattern p 2 (.ofMul f) (n*2) =
      Fourier.pattern p 2 (.ofMul (translate p (ZMod.unitOfCoprime 2 good) f)) n := by
  obtain ⟨E,orders,fixed,killed,red⟩ := prime_dyadic_hecke_half_divisor large good f ord
  by_cases zero : Pic0.mk E = 0
  · obtain ⟨c,h,e⟩ := scalar_power_of_principal_divisor p (n:=2) (by decide) _ E zero
      (fun v ↦ (orders v).symm)
    exact prime_step_of_scalar_power good f h c e
  · obtain ⟨c,h,w,e⟩ := vertical E orders fixed killed red zero
    exact prime_step_of_zero good f (dyadic_square_of_vertical_twist _ (fun v _ ↦ ⟨E.val v,orders v⟩) c h w e).2

end OggCES.J1.HeckeRelation
