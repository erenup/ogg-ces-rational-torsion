import OggCES.GammaOneArithmeticCusp
import OggCES.GammaOnePrimeGenus
import Theorems.Thm_ModularCurve_ord_qInftyPlaceBar
import Theorems.Thm_ModularCurve_natCard_place_ord_neg_laurentBaseChange_gamma1_eq_natCard_doubleCoset

/-! # Geometric cusps of X₁(p) and the Fourier order at infinity -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve

/-- The normalized order at the rational cusp at infinity agrees with the
order of the Laurent expansion for every geometric function. -/
theorem infinity_order (N : ℕ) (f : x1FunctionFieldBar N) :
    (infinityPlace N).ord f = (f : LaurentSeries (AlgebraicClosure ℚ)).order :=
  ord_qInftyPlaceBar _ ⟨geometricJ N,geometricJ_order N⟩ f

theorem infinity_order_j (N : ℕ) : (infinityPlace N).ord (geometricJ N) = -1 :=
  (infinity_order N _).trans (geometricJ_order N)

/-- At prime level p≥5 there are precisely p−1 geometric places at which j
has a pole. -/
theorem prime_geometric_cusp_count (p : ℕ) [Fact p.Prime] (large : 5 ≤ p) :
    Nat.card {v : GeometricPlace p // v.ord (geometricJ p) < 0} = p-1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact (natCard_place_ord_neg_laurentBaseChange_gamma1_eq_natCard_doubleCoset
    (AlgebraicClosure ℚ) p (geometricJ p) rfl).trans (prime_cusp_count p large)

end OggCES.J1.Cuspidal

