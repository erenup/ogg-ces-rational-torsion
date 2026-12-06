import OggCES.DyadicDivisorNormalization
import OggCES.GeometricFourierRadicalPair
import OggCES.ValuativeSquareCharts
import OggCES.FourierVerticalDVR
import OggCES.RationalLocalPadicComparison
import Theorems.Thm_GaloisRep_isLocalization_ratLocalizedAt

/-! # The vertical congruence in the actual Fourier expansion of a dyadic radicand -/

noncomputable section
open AlgebraicGeometry AlgebraicCurve IsLocalRing
open OggCES.J0 OggCES.J0.RationalFourier OggCES.J0.DyadicFourier
open OggCES.AffineGroupReduction OggCES.DyadicCover
namespace ModularCurve
open IgusaScheme JZeroNeronObjectAtP
variable (N : ℕ) [NeZero N]
local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "Xint" => ModularCurve.IgusaScheme N 2
local notation "Kq" => Weierstrass.Frac 2
local instance : IsIntegral Xint := IgusaScheme.isIntegral N 2

set_option backward.isDefEq.respectTransparency.types false in
/-- For the prescribed rational radicand, the rational square correction
comes from the modular function field itself. Its Fourier quotient lies
in 1 + 4 times the vertical local ring of ℤ₂[[q]]. -/
theorem jZero_fourier_vertical_congruence (odd : ¬ 2 ∣ N) (A : ValuationSubring Qbar)
    (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2]
    (D : Divisor.degZero (K := Qbar) (F := ↥Fbar))
    (nz : Pic0.mk D ≠ 0) (fixed : ∀ σ : Gal(Qbar/ℚ), σ • Pic0.mk D = Pic0.mk D)
    (torsion : IsOfFinAddOrder (Pic0.mk D)) (red : reductionModL A N (Pic0.mk D) = 0)
    (κ : F₀ˣ) (ordκ : ∀ v : Place Qbar Fbar, v.ord (rationalFunctionHom F₀ κ.val) = 2 * D.val v) :
    ∃ (a : ℚˣ) (h : F₀ˣ) (w : localRing), IsUnit (1+4*w) ∧
      fourierFraction N 2 (algebraMap ℚ F₀ a.val * κ.val/h.val^2) =
        1+4*algebraMap localRing Kq w := by
  obtain ⟨M,_,φ,_,_,a,charts⟩ := jZero_square_charts_of_dyadic_radicand N odd A hA D nz fixed torsion red κ ordκ
  have := GaloisRep.isLocalization_ratLocalizedAt (p := 2) Nat.prime_two
  have := vertical_localRing_isDiscreteValuationRing
  have proper := (isProper_and_smooth_and_geometricallyIntegral N 2 odd).1
  let σ := (algebraMap Series localRing).comp (PowerSeries.C.comp (localToPadic 2 (baseRing 2)))
  let P := fourierFraction N 2
  let τ := P.comp φ.symm.toRingHom
  have commute : τ.comp (SemistableModel.baseToFunctionField (igusaTo N 2)) = (algebraMap localRing Kq).comp σ :=
    rationalLocal_ringHom_ext 2 (baseRing 2) _ _
  obtain ⟨t,w,unit,eqn⟩ := charts.at_valuation_ring (igusaTo N 2) τ σ commute
  let h := Units.map φ.symm.toMonoidHom t
  refine ⟨a,h,w,unit,?_⟩
  have source : τ (φ (algebraMap ℚ F₀ a.val * κ.val)) = P (algebraMap ℚ F₀ a.val * κ.val) :=
    congrArg P (φ.symm_apply_apply _)
  change τ (φ (algebraMap ℚ F₀ a.val * κ.val)) = (P h.val)^2 * (1+4*algebraMap localRing Kq w) at eqn
  rw [source] at eqn
  change P ((algebraMap ℚ F₀ a.val * κ.val)/h.val^2) = _
  rw [map_div₀,map_pow]
  exact (div_eq_iff (pow_ne_zero _ ((map_ne_zero P).mpr h.ne_zero))).mpr (eqn.trans (mul_comm _ _))

end ModularCurve

