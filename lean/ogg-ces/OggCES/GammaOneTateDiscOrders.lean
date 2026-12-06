import OggCES.GammaOneFourierPlaceOrders
import OggCES.TateJLevelGerms

/-! # Orders of the actual X₁ rational Fourier fraction on the punctured Tate disc -/

noncomputable section

namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J0 OggCES.J1.Fourier WithZero

/-- At every arithmetic prime and every nonzero point in the open Tate disc, the order of the
Fourier fraction of f is divisible by n if its geometric divisor off the cusps is divisible by n. -/
theorem dvd_tate_disc_order (N p : ℕ) [NeZero N] [Fact p.Prime] (L : Type*)
    [NontriviallyNormedField L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [CharZero L] [IsAlgClosed L]
    {f : x1FunctionField N} {n : ℤ} (orders : ∀ v : GeometricPlace N,
      0 ≤ v.ord (geometricJ N) → n ∣ v.ord (rationalFunctionHom (x1FunctionField N) f))
    (β : L) (nz : β ≠ 0) (inside : ‖β‖ < 1) :
    n ∣ -log (DiscCenter.germValuation β (PadicDisc.integralGerm p L β inside (Fourier.fraction N f))) := by
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let : CharZero (DiscCenter.germs β) := charZero_of_injective_ringHom
    (f := TateLevel.constants L β) (TateLevel.constants L β).injective
  let e : AlgebraicClosure ℚ →ₐ[ℚ] L := IsAlgClosed.lift
  let c := (TateLevel.constants L β).comp e.toRingHom
  let i := (PadicDisc.integralGerm p L β inside).comp (Fourier.fraction N)
  apply dvd_order_at_realization N c i (DiscCenter.germValuation β) _ _ orders
  · intro a
    change DiscCenter.expNegOrder (meromorphicOrderAt (fun _ : L ↦ e a) β) ≤ 1
    exact (DiscCenter.expNegOrder_anti (analyticAt_const (v := e a) (x := β)).meromorphicOrderAt_nonneg).trans_eq rfl
  · change DiscCenter.germValuation β (PadicDisc.integralGerm p L β inside
      (Fourier.fraction N (rationalCoordinate N))) ≤ 1
    rw [fraction_rationalCoordinate]
    have h : AnalyticAt L TateJ.j β := (TateJ.analyticAt_value JFourier.unitSeries inside).div analyticAt_id nz
    have eqn : PadicDisc.integralGerm p L β inside IntegralFourier.j = DiscCenter.germOf β TateJ.j h.meromorphicAt :=
      Subtype.ext (PadicDisc.integralGerm_j p L β inside)
    rw [eqn, DiscCenter.germValuation_apply]
    exact (DiscCenter.expNegOrder_anti h.meromorphicOrderAt_nonneg).trans_eq rfl

end OggCES.J1.Cuspidal
