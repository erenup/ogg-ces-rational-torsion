import OggCES.DyadicHeckeDivisor
import OggCES.DyadicJacobianFourierSquare

/-! # The Hecke relation at ℓ = r = 2 on Γ₀(N) -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve ModularCurve IntegralFourier LargePrime PadicDisc FourierDivisor

variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N
local notation "F₀" => modularFunctionFieldFull N

private theorem pattern_at_rational_function (f : Functions N) :
    RationalFourier.rationalPattern N 2
      (.ofMul (Units.map (RationalFourier.fieldEquiv N).toMonoidHom f.toMul)) =
        rationalFourierPattern 2 N f := by
  apply congrArg (fun z : (Weierstrass.Frac 2)ˣ ↦ Weierstrass.pattern 2 (.ofMul z))
  apply Units.ext
  change specialize ℤ_[2] (((RationalFourier.fieldEquiv N).symm
    (RationalFourier.fieldEquiv N f.toMul.val)).val) = specialize ℤ_[2] f.toMul.val.val
  rw [RingEquiv.symm_apply_apply]

/-- The normalized unit of T₂f/f³ has a square root over ℤ₂ for every
rational function whose divisor on the open modular curve is even. -/
theorem unit_square_dyadic_hecke_quotient (odd : ¬ 2 ∣ N) (f : Functions N)
    (allowed : Allowed (openDivisor hn) 2 f) :
    let t := HeckeAtPrime.theta 2 (AffineHecke.onFunctions N 2 hn Nat.prime_two.ne_zero) f
    let z := ((padic 2).comp (fourier N) t).toMul
    (∃ U : Weierstrass.Series 2, PowerSeries.constantCoeff U = 1 ∧ U^2 = (Weierstrass.unitPart z).val) ∧
      rationalFourierPattern 2 N t = 0 := by
  intro t z
  obtain ⟨x,E,rep,orders⟩ := dyadic_hecke_half_divisor N odd f allowed
  let κ := Units.map (RationalFourier.fieldEquiv N).toMonoidHom t.toMul
  have h := jZero_hecke_difference_fourier_square N odd x.val x.property E rep κ orders
  have zero : rationalFourierPattern 2 N t = 0 := (pattern_at_rational_function N t).symm.trans h.2
  exact ⟨(EulerRoot.padic_root_iff_pattern_zero 2 _ (Weierstrass.constant_unitPart z)).mpr zero,zero⟩

/-- Lemma H for Γ₀ at the exceptional pair of primes. At every odd
positive level the dyadic Euler exponents satisfy e(2n) = e(n). -/
theorem dyadic_hecke_relation (odd : ¬ 2 ∣ N) (f : Functions N)
    (allowed : Allowed (openDivisor hn) 2 f) :
    ∀ n > 0, rationalFourierPattern 2 N f (n*2) = rationalFourierPattern 2 N f n := by
  have vanish := (unit_square_dyadic_hecke_quotient N odd f allowed).2
  have acts := GoodFourier.pattern_hecke (p:=2) (Nat.pos_of_ne_zero hn) (Nat.prime_two.coprime_iff_not_dvd.mpr odd) f
  apply hecke_recurrence 2 (by decide) _ _
  intro n _
  have eqn := congrFun vanish n
  rw [HeckeAtPrime.theta_apply,map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,sub_eq_zero] at eqn
  have sum := (congrFun acts n).symm.trans eqn
  rw [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at sum
  exact sum.trans (add_comm ..)

end OggCES.J0.UpstreamModular
