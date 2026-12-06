import OggCES.BadPlaceBounds
import OggCES.GammaOneLocalExpansion
import OggCES.GammaOneTateAlgebraicSupport
import OggCES.GammaOneTateDiscOrders

/-! # A common denominator for the distinguished local radicals on X₁ -/

noncomputable section

namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J0 OggCES.J1.Fourier PadicDisc Polynomial
open scoped Polynomial

theorem radical_pair_at_each_prime (N p : ℕ) [NeZero N] [Fact p.Prime] (f : (x1FunctionField N)ˣ)
    {n : ℕ} (hn : 0 < n) (orders : ∀ v : GeometricPlace N,
      0 ≤ v.ord (geometricJ N) → (n : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val)) :
    Nonempty (RadicalPair (fractionReduction (localFourierUnit N p f)) n) := by
  apply exists_radical_pair _ hn
  exact fun β nb hb ↦ dvd_tate_disc_order N p ℂ_[p] orders β nb hb

/-- One nonzero integer polynomial clears both local distinguished radical factors at every
prime of a prescribed finite family and still contains a prescribed initial clearing factor. -/
theorem clearing_at_bad_primes (N : ℕ) [NeZero N] (f : (x1FunctionField N)ˣ) {n : ℕ} (hn : 0 < n)
    (orders : ∀ v : GeometricPlace N,
      0 ≤ v.ord (geometricJ N) → (n : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime] (A : ℤ[X]) (ha : A ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∀ i, Nonempty (ClearingAt (localFourierUnit N (p i) f) n P) := by
  let z i := localFourierUnit N (p i) f
  let D i := fractionReduction (z i)
  let Q i := (D i).num * (D i).den
  have dist i : (Q i).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p i]) :=
    (D i).numDist.mul (D i).denDist
  have zero i : (Q i).coeff 0 ≠ 0 := by
    simpa only [Q, coeff_zero_eq_eval_zero, eval_mul] using
      (show (D i).num.eval 0 * (D i).den.eval 0 ≠ 0 by
        simpa only [← coeff_zero_eq_eval_zero] using mul_ne_zero (D i).numZero (D i).denZero)
  have alg (i : ι) (β : ℂ_[p i]) (root : ((Q i).map (coeffMap (p i) ℂ_[p i])).IsRoot β) :
      IsAlgebraic ℤ (TateJ.j β) := by
    have hb := root_norm_lt_one (p i) (dist i) root
    have nb : β ≠ 0 := by
      rintro rfl
      apply zero i
      have inj : Function.Injective (coeffMap (p i) ℂ_[p i]) :=
        (algebraMap ℚ_[p i] ℂ_[p i]).injective.comp Subtype.val_injective
      apply inj
      simpa [Polynomial.IsRoot, ← coeff_zero_eq_eval_zero] using root
    exact algebraic_tateJ_at_divisor N (p i) f.val f.ne_zero β nb hb
      (divisor_of_reduced_root (z i) β nb hb root)
  obtain ⟨P, hp, haP, clears⟩ := common_clearing_polynomial p Q dist zero alg A ha
  refine ⟨P, hp, haP, fun i ↦ ?_⟩
  obtain ⟨H⟩ := radical_pair_at_each_prime N (p i) f hn orders
  have pn : H.num ∣ Q i := dvd_mul_of_dvd_left (H.numPow ▸ dvd_pow_self _ hn.ne') _
  have pd : H.den ∣ Q i := dvd_mul_of_dvd_right (H.denPow ▸ dvd_pow_self _ hn.ne') _
  have both := (clears i).trans (map_dvd (PowerSeries.map (Int.castRingHom ℤ_[p i]))
    (PoleClearing.clearedJSeries_dvd_integralClearingForm P))
  exact ⟨⟨H, (map_dvd Polynomial.coeToPowerSeries.ringHom pn).trans both,
    (map_dvd Polynomial.coeToPowerSeries.ringHom pd).trans both⟩⟩

end OggCES.J1.Cuspidal
