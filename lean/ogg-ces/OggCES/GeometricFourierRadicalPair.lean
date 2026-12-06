import FourierGeometricOrders
import OggCES.UpstreamDiscPlaces
import OggCES.FourierDivisorToDisc

/-! # Prepared Fourier fractions of functions with divisible geometric divisor -/

noncomputable section
open AlgebraicCurve ModularCurve
namespace OggCES.J0.RationalFourier
variable (N p : ℕ) [NeZero N] [Fact p.Prime]
local notation "F₀" => modularFunctionFieldFull N
local notation "Qbar" => AlgebraicClosure ℚ
local notation "Fbar" => modularFunctionFieldBar N

/-- Expansion at infinity of an actual rational modular function as a
fraction of power series with p-adically integral coefficients. -/
def fourierFraction : ↥F₀ →+* Weierstrass.Frac p :=
  ((IntegralFourier.specialize ℤ_[p]).comp (IntegralFourier.jField N).subtype).comp (fieldEquiv N).symm.toRingHom

/-- If the geometric divisor of a rational function is divisible by n,
its two reduced distinguished Fourier polynomials at p are nth powers. -/
theorem radical_pair_of_geometric_orders {n : ℕ} (hn : 0 < n) (κ : F₀ˣ)
    (orders : ∀ v : Place Qbar Fbar, (n : ℤ) ∣ v.ord (rationalFunctionHom F₀ κ.val)) :
    Nonempty (PadicDisc.RadicalPair
      (PadicDisc.fractionReduction (Units.map (fourierFraction N p).toMonoidHom κ)) n) := by
  let L := ℂ_[p]
  let i : Qbar →ₐ[ℚ] L := IsAlgClosed.lift
  let e := IntermediateField.equivOfEq (laurentBaseChange_modularFunctionFieldFull_eq_modularFunctionFieldFullC L N)
  let j := e.symm.toRingEquiv.toRingHom.comp (geometricScalarHom i.toRingHom N)
  let t := (fieldEquiv N).symm κ.val
  have scalar (c : Qbar) : j (algebraMap Qbar Fbar c) = algebraMap L _ (i c) := by
    change e.symm (geometricScalarHom i.toRingHom N (algebraMap Qbar Fbar c)) = _
    rw [geometricScalarHom_algebraMap]
    exact e.symm.commutes _
  have rational : j (rationalFunctionHom F₀ κ.val) = (UpstreamModular.fieldEquiv L N).symm
      (FourierGalois.rationalInclusion L N (NeZero.ne N) (FourierDivisor.function (NeZero.ne N) t)) := by
    apply Subtype.ext
    change coeffMap i.toRingHom (coeffEmb Qbar (κ.val : LaurentSeries ℚ)) =
      FourierBaseChange.coefficients L (JFourier.asLaurent ℚ t.val)
    have coord : (κ.val : LaurentSeries ℚ) = JFourier.asLaurent ℚ t.val :=
      (congrArg (fun x : F₀ ↦ x.val) ((fieldEquiv N).apply_symm_apply κ.val)).symm
    rw [coord,← UpstreamModular.coeffEmb_eq,coeffEmb,coeffEmb,coeffMap_coeffMap]
    exact coeffMap_congr (Subsingleton.elim _ _) _
  apply PadicDisc.exists_radical_pair _ hn
  intro β nz hb
  change (n : ℤ) ∣ -WithZero.log (DiscCenter.germValuation β (PadicDisc.integralGerm p L β hb t.val))
  rw [← UpstreamModular.tateGerm_rationalFunction p L N β hb t,← rational]
  apply UpstreamModular.dvd_tateGerm_order_of_places p L N _ _ _ β nz hb
  intro w
  apply w.dvd_ord_map_of_forall (k := Qbar) j
  · intro c
    rw [scalar]
    exact w.algebraMap_mem' _
  · exact orders

end OggCES.J0.RationalFourier

