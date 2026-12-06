import OggCES.PrimeCuspidalPrincipals
import OggCES.CompactFourierGeometricOrders
import OggCES.CubicEtaCuspOrder
import Theorems.Thm_ModularCurve_ord_cuspInftyBar

/-! # Fourier and geometric coordinates of the cuspidal boundary -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve ModularCurve CompactWeil CompactChart CompactHecke NormalizedCharts
  FourierGalois IntegralFourier FourierDivisor CubicDescent

private theorem transfer_support {k L : Type*} [Field k] [Field L] [Algebra k L]
    {A B : IntermediateField k L} (eqn : A=B) (D : Divisor k A) (j : A) :
    (∀ w : Place k B, 0 ≤ w.ord (IntermediateField.equivOfEq eqn j) → changeDivisors eqn D w=0) ↔
      ∀ v : Place k A, 0 ≤ v.ord j → D v=0 := by subst B; rfl

/-- Geometric support over infinity in the normalized model is equivalent to
support at the FLT cusps, for actual divisors before passing to Picard groups. -/
theorem geometricWeil_boundary_iff (N : ℕ) [NeZero N] (D : Divisor Constants (modularFunctionFieldBar N)) :
    geometricWeil N D ∈ boundary Constants N (NeZero.ne N) ↔
      ∀ v : Place Constants (modularFunctionFieldBar N), 0 ≤ v.ord (CharPModel.jBar N) → D v=0 := by
  let hn := NeZero.ne N
  let h := geometric_field Constants N
  have emb : coeffEmb Constants jq = jqModC Constants := by
    rw [← jqModC_rat]
    exact map_jqModC (algebraMap ℚ Constants)
  have j : CharPModel.jBar N = geometricJ N := Subtype.ext (emb.trans (geometricJ_series N).symm)
  have jj : IntermediateField.equivOfEq h (geometricJ N) = NormalizedCharts.parameter Constants N hn :=
    (fieldEquiv Constants N).apply_symm_apply _
  rw [j,← transfer_support h D (geometricJ N),jj,mem_boundary_iff]
  constructor
  · intro mem v hv
    rw [← divisorEquiv_apply_center hn (changeDivisors h D) v]
    exact mem _ ((center_finite_iff Constants N v).mpr hv)
  · intro mem x hx
    obtain ⟨v,rfl⟩ := center_surjective hn x
    change divisorEquiv hn (changeDivisors h D) (center hn v) = 0
    rw [divisorEquiv_apply_center]
    exact mem v ((center_finite_iff Constants N v).mp hx)

private theorem order_coefficients (K : Type*) [Field K] [CharZero K] (x : LaurentSeries ℚ) :
    (FourierBaseChange.coefficients K x).order=x.order := by
  by_cases zero : x=0
  · simp [zero]
  have nz := (map_ne_zero (FourierBaseChange.coefficients K)).mpr zero
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [FourierBaseChange.coefficients_apply,Rat.cast_ne_zero,← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr zero
  · apply (HahnSeries.le_order_iff_forall nz).mpr
    intro i hi
    simp [HahnSeries.coeff_eq_zero_of_lt_order hi]

/-- The integer order read from the complex width-one expansion equals the
valuation at the actual geometric cusp at infinity. -/
theorem cuspInfty_order_fourier (N : ℕ) [NeZero N] (f : Functions N) :
    (cuspInftyBar N).ord (rationalFunctionHom (modularFunctionFieldFull N) (RationalFourier.fieldEquiv N f.toMul.val)) =
      cuspOrder f := by
  rw [ord_cuspInftyBar]
  change (coeffEmb Constants (RationalFourier.laurent f.toMul.val.val)).order = (JFourier.asLaurent ℂ f.toMul.val.val).order
  rw [coeffEmb_eq,← FourierBaseChange.coefficients_asLaurent ℂ,order_coefficients,order_coefficients]
  rfl

end OggCES.J0.UpstreamModular
