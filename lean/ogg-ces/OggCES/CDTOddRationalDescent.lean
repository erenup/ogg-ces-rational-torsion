import OggCES.CDTOddTranslatedRoot
import OggCES.SupportedPatternInduction

/-! The two inputs to level induction, on the arithmetic modular function
fields and their actual open-place divisors. -/

section
noncomputable section
namespace OggCES.J0.PadicDisc
open CDT.WeakFields IntegralFourier FourierDivisor LargePrime CongruenceFourier

theorem ordinary_rational_factor_of_radicalIhara {N ℓ : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ)
    (ihara : RadicalIhara ℓ) (hn : 0<N) (x : jField N) (nx : x.val≠0)
    (divisor : OrdersDivisible hn.ne' x ℓ)
    (zero : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx))=0) :
    ∃ b : jField N, ∃ c : ℚ, c ≠ 0 ∧ x.val=algebraMap ℚ K c*b.val^ℓ :=
  rational_factor_of_zero_pattern_of_criteria (rootFourierCriteria_of_radicalIhara large ihara)
    hn large x nx divisor zero

theorem supported_rational_factor_of_radicalIhara {M ℓ r : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ)
    (ihara : RadicalIhara ℓ) (hm : 0<M) (hr : r.Prime) (a : jField (r*M)) (nz : a.val≠0)
    (divisor : OrdersDivisible (Nat.mul_pos hr.pos hm).ne' a ℓ)
    (supp : ∀ j>0, ¬r∣j → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ a nz)) j=0) :
    ∃ v : jField M, ∃ b : jField (r*M), ∃ c : ℚ, c≠0 ∧ v.val≠0 ∧ b.val≠0 ∧
      a.val=algebraMap ℚ K c*(degeneracy hr.ne_zero (dvd_refl (r*M)) v).val*b.val^ℓ :=
  rational_factor_of_supported_pattern_of_criteria (rootFourierCriteria_of_radicalIhara large ihara)
    hm hr large a nz divisor supp

theorem splits_of_zero_pattern_of_radicalIhara {N ℓ : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ)
    (ihara : RadicalIhara ℓ) (hn : 0<N) (u : Functions N) (divisor : Allowed (openDivisor hn.ne') ℓ u)
    (zero : rationalFourierPattern ℓ N u=0) : Splits (openDivisor hn.ne') ℓ u :=
  splits_of_zero_pattern_of_criteria (rootFourierCriteria_of_radicalIhara large ihara) hn large u divisor zero

theorem descend_supported_of_radicalIhara {N ℓ r : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ)
    (ihara : RadicalIhara ℓ) (hn : 0<N) (hr : r.Prime) (dr : r∣N) (u : Functions N)
    (divisor : Allowed (openDivisor hn.ne') ℓ u)
    (supp : ∀ j>0, ¬r∣j → rationalFourierPattern ℓ N u j=0) :
    ∃ v : Functions (N/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd hn dr) hr.pos).ne') ℓ v ∧
      (∀ j>0, rationalFourierPattern ℓ (N/r) v j = rationalFourierPattern ℓ N u (j*r)) ∧
      Splits (openDivisor hn.ne') ℓ (u-pull N r v) :=
  descend_supported_rational_of_criteria (rootFourierCriteria_of_radicalIhara large ihara)
    hn hr dr large u divisor supp
end OggCES.J0.PadicDisc
