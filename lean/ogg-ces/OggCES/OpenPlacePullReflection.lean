import OggCES.OpenPlaceComplexLift
import OggCES.InteriorReflectOrders

/-! Divisibility of the affine divisor is reflected by the actual Fourier
degeneracy map for primes at least five. The supported Kummer branch thus
gives an admissible lower-level function. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier.OpenPlace
open IsDedekindDomain GlobalTate UpperHalfPlane WithZero FourierDivisor IntegralFourier

theorem reflect_orders {M N r ℓ : ℕ} (hm : 0 < M) (hn : 0 < N) (hr : 0 < r)
    (d : r*M ∣ N) (hp : ℓ.Prime) (large : 5 ≤ ℓ) (f : jField M)
    (divisor : OrdersDivisible hn.ne' (degeneracy hr.ne' d f) ℓ) : OrdersDivisible hm.ne' f ℓ :=
  reflect_orders_at_lifts hm hn hr d hp large f (closed_point_lift hm) divisor

theorem allowed_of_pull {N r ℓ : ℕ} (hn : 0 < N) (hr : 0 < r)
    (dr : r ∣ N) (hp : ℓ.Prime) (large : 5 ≤ ℓ) (v : Functions (N/r))
    (divisor : LargePrime.Allowed (openDivisor hn.ne') ℓ (pull N r v)) :
    LargePrime.Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd hn dr) hr).ne') ℓ v := by
  apply (openDivisor_multiple_iff _ v ℓ).2
  apply reflect_orders (Nat.div_pos (Nat.le_of_dvd hn dr) hr) hn hr (by rw [Nat.mul_div_cancel' dr]) hp large
  have up := (openDivisor_multiple_iff hn.ne' _ ℓ).1 divisor
  unfold pull at up
  rw [dif_pos ⟨hr.ne',dr⟩] at up
  exact up

end OggCES.J0.CongruenceFourier.OpenPlace

namespace OggCES.J0.PadicDisc
open IntegralFourier FourierDivisor TraceCongruence

theorem allowed_factor_of_supported_pattern (cdt : IntegerCDT) {N ℓ r : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (hr : r.Prime) (dr : r ∣ N) (large : 5 ≤ ℓ) (u : Functions N)
    (divisor : LargePrime.Allowed (openDivisor hn.ne') ℓ u)
    (supported : ∀ i > 0, ¬r ∣ i → Weierstrass.pattern ℓ
      (Additive.ofMul (fourierUnit ℓ u.toMul.val (fun h ↦ u.toMul.ne_zero (Subtype.ext h)))) i = 0) :
    ∃ v : Functions (N/r), LargePrime.Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd hn dr) hr.pos).ne') ℓ v ∧
      LargePrime.Splits (openDivisor hn.ne') ℓ (u-pull N r v) := by
  obtain ⟨v,c,b,zero,eqn⟩ := units_factor_of_supported_pattern cdt hn hr dr large u divisor supported
  obtain ⟨D,hm⟩ := divisor
  have dv : LargePrime.Allowed (openDivisor hn.ne') ℓ (pull N r v) := by
    refine ⟨D-openDivisor hn.ne' b,?_⟩
    rw [eqn,map_add,map_add,map_nsmul,zero,zero_add] at hm
    rw [smul_sub,← hm,add_sub_cancel_right]
  exact ⟨v,CongruenceFourier.OpenPlace.allowed_of_pull hn hr.pos dr Fact.out large v dv,
    c,b,zero,by rw [eqn]; abel⟩

end OggCES.J0.PadicDisc
