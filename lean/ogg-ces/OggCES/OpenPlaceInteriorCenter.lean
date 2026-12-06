import OggCES.OpenPlacePolynomial

/-! A complex branch where a separating function and its parameter vanish
detects the normalized valuation of the prescribed rational closed point. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier.OpenPlace
open IsDedekindDomain Polynomial GlobalTate UpperHalfPlane WithZero
open scoped Polynomial
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable
variable {N : ℕ} (hn : 0 < N)
local notation "A" => affineRing ℚ N hn.ne'
local notation "K" => field ℚ N hn.ne'

theorem lift_of_simultaneous_zero (v : HeightOneSpectrum A) (P : ℚ[X]) (ir : Irreducible P)
    (b : A) (z : ℍ) (root : aeval (analyticJ z) P = 0)
    (small : ComplexFourier.interiorValuation hn z (b.val : K) < 1)
    (unique : ∀ w : HeightOneSpectrum A, algebraMap ℚ[X] A P ∈ w.asIdeal → b ∈ w.asIdeal → w=v) :
    ∃ m : ℤ, 0 < m ∧ m ≤ 3 ∧ ∀ x : K, -log (ComplexFourier.interiorValuation hn z x) =
      m * -log (v.valuation K x) := by
  let t := algebraMap ℚ[X] A P
  obtain ⟨k,hk,le,ord⟩ := ComplexFourier.polynomial_order_j hn P ir.ne_zero ir.separable z root
  have nt : t ≠ 0 := by
    intro e
    have ev := congrArg (algebraMap A K) e
    change polynomialBase ℚ N hn.ne' P = 0 at ev
    rw [ev,map_zero] at ord
    exact exp_ne_zero ord.symm
  have st : ComplexFourier.interiorValuation hn z (algebraMap A K t) < 1 := by
    rw [show algebraMap A K t = polynomialBase ℚ N hn.ne' P from rfl,ord,← exp_zero]
    exact exp_lt_exp.mpr (by exact_mod_cast neg_neg_of_pos (Int.natCast_pos.mpr hk))
  obtain ⟨w,ew,mem⟩ := OpenPlaceSeparation.exists_center_of_small _ (ComplexFourier.interior_bounded hn z) nt st
  obtain rfl := unique w ((mem t).2 st) ((mem b).2 small)
  obtain ⟨m,hm,eqn⟩ := OpenPlaceSeparation.order_multiplier w ew
  refine ⟨m,hm,?_,eqn⟩
  have eval := eqn (polynomialBase ℚ N hn.ne' P)
  rw [ord,log_exp,neg_neg] at eval
  have pos : 0 < -log (w.valuation K (polynomialBase ℚ N hn.ne' P)) := by nlinarith
  have lo : 1 ≤ -log (w.valuation K (polynomialBase ℚ N hn.ne' P)) := pos
  have upper : (k : ℤ) ≤ 3 := by exact_mod_cast le
  nlinarith

end OggCES.J0.CongruenceFourier.OpenPlace
