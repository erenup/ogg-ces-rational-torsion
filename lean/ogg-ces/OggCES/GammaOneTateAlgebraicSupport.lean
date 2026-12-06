import OggCES.ArithmeticDiscPoles
import OggCES.GammaOneFourierPlaceOrders
import Theorems.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_jqModC_qExpFunctionFieldC_le_index

/-! # Algebraicity of the Tate j-value at a zero or pole of an X₁ function -/

noncomputable section

namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 OggCES.J1.Fourier
open scoped RatFunc IntermediateField

/-- The rational function field of X₁(N) is finite over the rational j-line. -/
theorem finite_over_rationalCoordinate (N : ℕ) [NeZero N] :
    letI : Algebra ℚ (x1FunctionField N) := (x1FunctionField N).toSubalgebra.algebra
    FiniteDimensional (IntermediateField.adjoin ℚ ({rationalCoordinate N} : Set (x1FunctionField N)))
      (x1FunctionField N) := by
  let : Algebra ℚ (x1FunctionField N) := (x1FunctionField N).toSubalgebra.algebra
  have ht : ModularGroup.T ∈ Gamma1 N := by rw [Gamma1_mem]; simp [ModularGroup.T]
  exact (finiteDimensional_and_finrank_adjoin_jqModC_qExpFunctionFieldC_le_index ℚ (Gamma1 N)
    ht (Gamma1 N) le_rfl (fun _ h ↦ Or.inl h) (rationalCoordinate N) rfl).1

/-- At any analytic realization of the arithmetic function field, the j-value is
algebraic at every zero or pole of a nonzero rational function. -/
theorem algebraic_j_at_realization (N : ℕ) [NeZero N] {L : Type*} [NontriviallyNormedField L]
    [CompleteSpace L] [CharZero L] [Algebra ℤ L] {β : L} (ρ : x1FunctionField N →+* DiscCenter.germs β)
    (Jfun : L → L) (hol : AnalyticAt L Jfun β)
    (coord : (ρ (rationalCoordinate N)).val = (Jfun : Filter.Germ (nhdsWithin β {β}ᶜ) L))
    (f : x1FunctionField N) (hf : f ≠ 0) (support : DiscCenter.germValuation β (ρ f) ≠ 1) :
    IsAlgebraic ℤ (Jfun β) := by
  let E := x1FunctionField N
  let : Algebra ℚ E := E.toSubalgebra.algebra
  let J := rationalCoordinate N
  let A := IntermediateField.adjoin ℚ ({J} : Set E)
  have tr : Transcendental ℚ J := by
    intro h
    have v := h.algHom (Fourier.fraction N).toRatAlgHom
    change IsAlgebraic ℚ (Fourier.fraction N (rationalCoordinate N)) at v
    rw [fraction_rationalCoordinate] at v
    exact IntegralFourier.j_transcendental v
  obtain ⟨e, eX⟩ : ∃ e : RatFunc ℚ ≃+* A, (e RatFunc.X : E) = J := by
    let : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
    let : Algebra ℚ A := A.algebra'
    exact ⟨(RatFunc.algEquivOfTranscendental J tr).toRingEquiv, RatFunc.algEquivOfTranscendental_X J tr⟩
  let : Algebra (RatFunc ℚ) A := e.toRingHom.toAlgebra
  let : Algebra (RatFunc ℚ) E := (A.subtype.comp e.toRingHom).toAlgebra
  let : IsScalarTower (RatFunc ℚ) A E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional (RatFunc ℚ) A :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc ℚ) A) e.surjective
  let : FiniteDimensional A E := finite_over_rationalCoordinate N
  let : FiniteDimensional (RatFunc ℚ) E := Module.Finite.trans A E
  apply DiscCenter.algebraic_coordinate_of_nontrivial_order ρ Jfun hol _ f hf
    (Algebra.IsAlgebraic.isAlgebraic f) support
  have coordinate : algebraMap (RatFunc ℚ) E RatFunc.X = J := eX
  exact coordinate ▸ coord

theorem algebraic_tateJ_at_divisor (N p : ℕ) [NeZero N] [Fact p.Prime] (f : x1FunctionField N)
    (hf : f ≠ 0) (β : ℂ_[p]) (nb : β ≠ 0) (hb : ‖β‖ < 1)
    (support : DiscCenter.germValuation β (PadicDisc.integralGerm p ℂ_[p] β hb (Fourier.fraction N f)) ≠ 1) :
    IsAlgebraic ℤ (TateJ.j β) := by
  let ρ := (PadicDisc.integralGerm p ℂ_[p] β hb).comp (Fourier.fraction N)
  apply algebraic_j_at_realization N ρ TateJ.j
    ((TateJ.analyticAt_value JFourier.unitSeries hb).div analyticAt_id nb) _ f hf support
  change (PadicDisc.integralGerm p ℂ_[p] β hb (Fourier.fraction N (rationalCoordinate N))).val = _
  rw [fraction_rationalCoordinate, PadicDisc.integralGerm_j]

end OggCES.J1.Cuspidal
