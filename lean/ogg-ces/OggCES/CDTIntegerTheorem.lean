import OggCES.CDTOrbitGrowth
import OggCES.CDTWeakOrbitDegree
import OggCES.AllWeightsConjugate

/-! The integer and number-field forms of the unbounded denominators theorem. -/

section

namespace OggCES.CDT.WeakFields

/-- A weak modular form for a finite-index group with an integer Fourier
expansion is a congruence modular form. -/
theorem integerCDT : J0.TraceCongruence.IntegerCDT := by
  apply integerCDT_of_packet_orbit_bound
  intro n hn ι _ a
  exact orbit_index_le_relative_degree hn a

/-- For a number field, bounded denominators imply congruence at every
complex embedding, in every integral weight. -/
theorem numberFieldCDT {K : Type*} [Field K] [NumberField K] (ι : K →ₐ[ℚ] ℂ) :
    J0.CongruenceFourier.NumberFieldCDT ι :=
  J0.ArchConvergence.numberFieldCDT_of_integerCDT integerCDT ι

end OggCES.CDT.WeakFields
