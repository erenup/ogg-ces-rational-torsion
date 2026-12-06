import OggCES.DyadicFourierFraction
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Ideal

/-! # The valuation ring of the dyadic Fourier disc at its vertical prime -/

noncomputable section
namespace OggCES.J0.DyadicFourier
open IsLocalRing

theorem verticalIdeal_eq_span : verticalIdeal = Ideal.span {(2 : Series)} := by
  ext a
  rw [mem_vertical_iff,Ideal.mem_span_singleton]

/-- The local ring at the vertical prime of ℤ₂[[q]] has uniformizer 2. -/
theorem maximalIdeal_vertical_localRing : maximalIdeal localRing = Ideal.span {(2 : localRing)} := by
  calc
    _ = verticalIdeal.map (algebraMap Series localRing) := (IsLocalization.AtPrime.map_eq_maximalIdeal verticalIdeal localRing).symm
    _ = (Ideal.span {(2 : Series)}).map (algebraMap Series localRing) :=
      congrArg (fun I : Ideal Series ↦ I.map (algebraMap Series localRing)) verticalIdeal_eq_span
    _ = _ := by rw [Ideal.map_span,Set.image_singleton,map_ofNat]

theorem vertical_localRing_isDiscreteValuationRing : IsDiscreteValuationRing localRing := by
  have nz : (2 : localRing) ≠ 0 := by
    intro h
    apply prime_two_series.ne_zero
    exact (IsLocalization.injective localRing verticalIdeal.primeCompl_le_nonZeroDivisors)
      (by simpa only [map_ofNat,map_zero] using h)
  have notField : ¬ IsField localRing := by
    intro h
    have zero := (isField_iff_maximalIdeal_eq.mp h)
    rw [maximalIdeal_vertical_localRing,Ideal.span_singleton_eq_bot] at zero
    exact nz zero
  apply ((IsDiscreteValuationRing.TFAE localRing notField).out 4 0).mp
  exact ⟨2,maximalIdeal_vertical_localRing⟩

end OggCES.J0.DyadicFourier

