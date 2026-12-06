import OggCES.TowerInteriorValuations
import OggCES.TowerMultiplyCoordinate
import OggCES.SupportedRationalFactor

section
noncomputable section
namespace OggCES.J0.CongruenceFourier.OpenPlace
open IsDedekindDomain GlobalTate UpperHalfPlane WithZero FourierDivisor IntegralFourier
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

theorem reflect_orders_at_lifts {M N r ℓ : ℕ} (hm : 0 < M) (hn : 0 < N) (hr : 0 < r)
    (d : r*M ∣ N) (hp : ℓ.Prime) (large : 5 ≤ ℓ) (f : jField M)
    (lifts : ∀ v : HeightOneSpectrum (affineRing ℚ M hm.ne'), ∃ (z : ℍ) (m : ℤ),
      0 < m ∧ m ≤ 3 ∧ ∀ x : field ℚ M hm.ne', -log (ComplexFourier.interiorValuation hm z x) =
        m * -log (v.valuation _ x))
    (divisor : OrdersDivisible hn.ne' (degeneracy hr.ne' d f) ℓ) : OrdersDivisible hm.ne' f ℓ := by
  intro v
  obtain ⟨z,m,pos,le,ord⟩ := lifts v
  have up := DiscCenter.dvd_order_of_affine_divisor _
    (ComplexFourier.interior_bounded hn (dividePoint hr z)) (function hn.ne' (degeneracy hr.ne' d f)) ℓ divisor
  change (ℓ:ℤ) ∣ -log (ComplexFourier.interiorValuation hn (dividePoint hr z) (functionHom hn.ne' (degeneracy hr.ne' d f))) at up
  rw [← towerValuation_rational hn,← towerValuation_divide hr,divide_degeneracy,towerValuation_rational hm,ord] at up
  have prime : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hp
  apply (prime.dvd_mul.mp up).resolve_left
  intro e
  have bound := Int.le_of_dvd pos e
  omega

end OggCES.J0.CongruenceFourier.OpenPlace
