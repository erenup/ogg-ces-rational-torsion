import OggCES.GammaOneCongruenceRadicals

/-! # Composite-degree translation radicals on the arithmetic congruence tower -/

noncomputable section

namespace OggCES.J1.Cuspidal

open ModularCurve OggCES.J0 CongruenceFourier PadicDisc OggCES.J1.Fourier

/-- A factorization of the normalized local unit at every residue prime puts
the meromorphic translated root of arbitrary positive degree in the tower. -/
theorem translated_tower_root_of_factors (N n r : ℕ) [NeZero N] (hn : 0 < n) (hr : 0 < r)
    (f : (x1FunctionField N)ˣ)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (n : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    (factors : TranslationFactors N n r hr.ne' f) :
    let a := (towerEmbedding N f.val).val
    ∃ y : tower, y^n = rationalShift hr a / a := by
  obtain ⟨G,hG⟩ := exists_rational_expansion (Fourier.fraction N f.val) ((map_ne_zero _).mpr f.ne_zero)
  obtain ⟨M⟩ := normalized_cusp_model N f hG
  obtain ⟨⟨R⟩,⟨T⟩⟩ := cuspRoots_of_geometric_divisor N n r hn hr f orders
  obtain ⟨A,an,clear⟩ := holomorphic_root_clearings N n hn hr f M R T
  have cdt (E : IntermediateField ℚ ℂ) [NumberField E] : NumberFieldCDT E.val :=
    OggCES.CDT.WeakFields.numberFieldCDT E.val
  obtain ⟨P,pn,dv,bnd⟩ := bounded_translated_cusp_of_factors hn f orders hG M hr T factors A an
  exact tower_power_of_cusp_root _ T (T.inField_of_translated_clearing cdt hr P pn bnd (clear P pn dv).2)

end OggCES.J1.Cuspidal
